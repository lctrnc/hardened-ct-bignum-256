// ============================================================================
// HARDENED CONSTANT-TIME 256/512-BIT BIGNUM & PHYSICAL-SEEDED NONCE ENGINE
// Author: Andres Sebastian Pirolo (ORCID: 0009-0004-3899-1222)
// Companion Physical Seeder (NIST SP 800-90B v2.8): 10.5281/zenodo.19622897
// License: PolyForm Noncommercial License 1.0.0
//
// Zero external dependencies, zero OS entropy syscalls, portable C++17:
//  1. Exact 256-bit & 512-bit arithmetic with compiler value barriers and
//     optional ARM64 FEAT_DIT (Data Independent Timing) RAII guard:
//       - u256_add (256-bit exact + carry_out)
//       - u256_sub (256-bit branchless arithmetic + borrow_out)
//       - u256_mul64 (exact 256x64 -> 320-bit)
//       - u256_mul256_exact (exact 256x256 -> 512-bit schoolbook)
//       - u256_sqr256_exact (exact 256 -> 512-bit, 10-mul symmetric)
//       - mont_mul_cios_256 (branchless 256-bit Montgomery CIOS for any odd
//         modulus, verified on ZKP BN254 scalar field r & secp256k1 prime p)
//  2. Physically-seeded 256-bit cryptographic nonce generation:
//       - Mode 1 Priv B Fast physical seeder with online NIST SP 800-90B §4.4
//         RCT/APT health gates (raw seed redacted from logs)
//       - RFC 8439 ChaCha20 256-bit nonce stream (verified against RFC 8439 §2.4.2)
//       - FIPS 180-4 SHA-256 / RFC 2104 HMAC-SHA256 DRBG 256-bit nonce stream
//       - Volatile stack zeroization (secure_zero) of all secret states
//  3. Statistically rigorous benchmarks (31 interleaved reps, exact 97.1% CI):
//       - Pure arithmetic throughput on Core 4, Core 7, and 8-Thread Aggregate
//         (restored 8-CPU affinity, zero false sharing, zero RAM bottleneck)
//       - Cryptographic 256-bit nonce throughput on Core 4, Core 7, and 8 Threads
//
// Compile:
//   g++ -O3 -std=c++17 bignum_hardened.cpp -o bignum_hardened && ./bignum_hardened
// ============================================================================
#include <iostream>
#include <vector>
#include <thread>
#include <atomic>
#include <chrono>
#include <random>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <iomanip>
#include <fstream>
#include <sstream>
#include <algorithm>
#include <string>
#include <ctime>
#include <cstdio>
#ifdef __linux__
#include <sched.h>
#include <sys/auxv.h>
#endif

using namespace std;
using namespace chrono;

static constexpr int NUM_THREADS = 8;
static constexpr int REPS = 31; // Exact median [15], 97.1% CI [9, 21]

struct DualLog {
    ostringstream buf;
    template <typename T>
    DualLog& operator<<(const T& x) { cout << x; buf << x; return *this; }
    DualLog& operator<<(ostream& (*pf)(ostream&)) { cout << pf; buf << pf; return *this; }
    void flush_to_file(const string& path) const {
        ofstream f(path, ios::out | ios::trunc);
        f << buf.str();
    }
};

static inline void secure_zero(void* p, size_t n) noexcept {
    volatile uint8_t* vp = static_cast<volatile uint8_t*>(p);
    while (n--) *vp++ = 0;
}

static inline uint64_t ct_barrier_u64(uint64_t x) noexcept {
#if defined(__GNUC__) || defined(__clang__)
    asm volatile("" : "+r"(x) ::);
#endif
    return x;
}

static bool g_has_feat_dit = false;

static bool detect_arm64_dit() noexcept {
#if defined(__aarch64__) && defined(__linux__)
    unsigned long hwcap = getauxval(AT_HWCAP);
    return (hwcap & (1UL << 24)) != 0;
#else
    return false;
#endif
}

struct DitGuard {
#if defined(__aarch64__)
    uint64_t prev = 0;
    bool active = false;
    DitGuard() noexcept {
        if (g_has_feat_dit) {
            asm volatile("mrs %0, s3_3_c4_c2_5" : "=r"(prev));
            uint64_t next = prev | (1ULL << 24);
            asm volatile("msr s3_3_c4_c2_5, %0\n\tisb" :: "r"(next) : "memory");
            active = true;
        }
    }
    ~DitGuard() noexcept {
        if (active) {
            asm volatile("msr s3_3_c4_c2_5, %0\n\tisb" :: "r"(prev) : "memory");
        }
    }
#else
    DitGuard() noexcept {}
    ~DitGuard() noexcept {}
#endif
};

static string now_timestamp() {
    time_t t = time(nullptr);
    char tmp[64];
    strftime(tmp, sizeof(tmp), "%Y-%m-%d %H:%M:%S", localtime(&t));
    return string(tmp);
}

static string read_cmd_line(const char* cmd) {
#if defined(__linux__)
    FILE* fp = popen(cmd, "r");
    if (!fp) return "";
    char buf[128] = {};
    string out;
    if (fgets(buf, sizeof(buf), fp)) out = buf;
    pclose(fp);
    while (!out.empty() && (out.back() == '\n' || out.back() == '\r' || out.back() == ' ')) out.pop_back();
    return out;
#else
    (void)cmd; return "";
#endif
}

static inline uint64_t hw_cycle() noexcept {
#if defined(__aarch64__)
    uint64_t v; asm volatile("isb\n\tmrs %0, cntvct_el0" : "=r"(v) :: "memory"); return v;
#elif defined(__x86_64__)
    unsigned lo, hi; __asm__ __volatile__("lfence\n\trdtsc" : "=a"(lo), "=d"(hi) :: "memory");
    return ((uint64_t)hi << 32) | lo;
#else
    return (uint64_t)high_resolution_clock::now().time_since_epoch().count();
#endif
}

static bool pin_current_thread(int core_id) {
#ifdef __linux__
    if (core_id < 0) return false;
    cpu_set_t cs; CPU_ZERO(&cs); CPU_SET(core_id, &cs);
    return sched_setaffinity(0, sizeof(cs), &cs) == 0;
#else
    (void)core_id; return false;
#endif
}

// ============================================================================
// 1. FIPS 180-4 SHA-256, RFC 2104 HMAC-SHA256 & RFC 8439 CHACHA20
// ============================================================================
class Sha256 {
    uint32_t h[8];
    uint8_t buf[64];
    size_t buf_len;
    uint64_t total_bits;

    static inline uint32_t rotr32(uint32_t x, int n) noexcept { return (x >> n) | (x << (32 - n)); }

    void compress(const uint8_t blk[64]) noexcept {
        static constexpr uint32_t K[64] = {
            0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
            0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
            0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
            0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
            0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
            0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
            0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
            0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
        };
        uint32_t w[64];
        for (int i = 0; i < 16; ++i)
            w[i] = ((uint32_t)blk[4*i]<<24)|((uint32_t)blk[4*i+1]<<16)|((uint32_t)blk[4*i+2]<<8)|blk[4*i+3];
        for (int i = 16; i < 64; ++i) {
            uint32_t s0 = rotr32(w[i-15],7)^rotr32(w[i-15],18)^(w[i-15]>>3);
            uint32_t s1 = rotr32(w[i-2],17)^rotr32(w[i-2],19)^(w[i-2]>>10);
            w[i] = w[i-16] + s0 + w[i-7] + s1;
        }
        uint32_t a=h[0],b=h[1],c=h[2],d=h[3],e=h[4],f=h[5],g=h[6],hh=h[7];
        for (int i = 0; i < 64; ++i) {
            uint32_t S1 = rotr32(e,6)^rotr32(e,11)^rotr32(e,25);
            uint32_t ch = (e&f)^((~e)&g);
            uint32_t t1 = hh + S1 + ch + K[i] + w[i];
            uint32_t S0 = rotr32(a,2)^rotr32(a,13)^rotr32(a,22);
            uint32_t maj = (a&b)^(a&c)^(b&c);
            uint32_t t2 = S0 + maj;
            hh=g; g=f; f=e; e=d+t1; d=c; c=b; b=a; a=t1+t2;
        }
        h[0]+=a; h[1]+=b; h[2]+=c; h[3]+=d; h[4]+=e; h[5]+=f; h[6]+=g; h[7]+=hh;
        secure_zero(w, sizeof(w));
    }

public:
    Sha256() { reset(); }
    ~Sha256() { secure_zero(h, sizeof(h)); secure_zero(buf, sizeof(buf)); }
    void reset() noexcept {
        h[0]=0x6a09e667; h[1]=0xbb67ae85; h[2]=0x3c6ef372; h[3]=0xa54ff53a;
        h[4]=0x510e527f; h[5]=0x9b05688c; h[6]=0x1f83d9ab; h[7]=0x5be0cd19;
        buf_len = 0; total_bits = 0;
    }
    void update(const uint8_t* data, size_t len) noexcept {
        total_bits += (uint64_t)len * 8ULL;
        size_t i = 0;
        if (buf_len > 0) {
            while (i < len && buf_len < 64) buf[buf_len++] = data[i++];
            if (buf_len == 64) { compress(buf); buf_len = 0; }
        }
        while (i + 64 <= len) { compress(data + i); i += 64; }
        if (i < len) { size_t rem = len - i; memcpy(buf + buf_len, data + i, rem); buf_len += rem; }
    }
    void finalize(uint8_t out[32]) noexcept {
        buf[buf_len++] = 0x80;
        if (buf_len > 56) {
            while (buf_len < 64) buf[buf_len++] = 0x00;
            compress(buf); buf_len = 0;
        }
        while (buf_len < 56) buf[buf_len++] = 0x00;
        for (int i = 7; i >= 0; --i) buf[buf_len++] = (uint8_t)((total_bits >> (i * 8)) & 0xFF);
        compress(buf);
        for (int i = 0; i < 8; ++i) {
            out[4*i+0] = (uint8_t)(h[i] >> 24); out[4*i+1] = (uint8_t)(h[i] >> 16);
            out[4*i+2] = (uint8_t)(h[i] >> 8);  out[4*i+3] = (uint8_t)(h[i]);
        }
    }
    static string to_hex(const uint8_t* d, size_t n) {
        static const char* hex = "0123456789abcdef";
        string s; s.reserve(n * 2);
        for (size_t i = 0; i < n; ++i) { s.push_back(hex[d[i]>>4]); s.push_back(hex[d[i]&0xF]); }
        return s;
    }
};

static void hmac_sha256(const uint8_t* key, size_t klen,
                        const uint8_t* msg, size_t mlen, uint8_t out[32]) noexcept {
    uint8_t kblock[64] = {};
    if (klen > 64) { Sha256 s; s.update(key, klen); s.finalize(kblock); }
    else memcpy(kblock, key, klen);
    uint8_t ipad[64], opad[64];
    for (int i = 0; i < 64; ++i) { ipad[i] = kblock[i] ^ 0x36; opad[i] = kblock[i] ^ 0x5c; }
    uint8_t inner[32];
    { Sha256 s1; s1.update(ipad, 64); s1.update(msg, mlen); s1.finalize(inner); }
    { Sha256 s2; s2.update(opad, 64); s2.update(inner, 32); s2.finalize(out); }
    secure_zero(kblock, sizeof(kblock));
    secure_zero(ipad, sizeof(ipad));
    secure_zero(opad, sizeof(opad));
    secure_zero(inner, sizeof(inner));
}

static inline uint32_t load_le32(const uint8_t* p) noexcept {
    return (uint32_t)p[0] | ((uint32_t)p[1]<<8) | ((uint32_t)p[2]<<16) | ((uint32_t)p[3]<<24);
}
static inline void store_le32(uint8_t* p, uint32_t v) noexcept {
    p[0]=(uint8_t)v; p[1]=(uint8_t)(v>>8); p[2]=(uint8_t)(v>>16); p[3]=(uint8_t)(v>>24);
}
static inline uint32_t rotl32(uint32_t x, int n) noexcept { return (x << n) | (x >> (32 - n)); }

struct ChaCha20NonceGen {
    uint32_t st[16];
    uint32_t ctr = 1;
    uint8_t buf[64];
    int pos = 64;

    ~ChaCha20NonceGen() { secure_zero(st, sizeof(st)); secure_zero(buf, sizeof(buf)); }

    void seed(const uint8_t key[32], const uint8_t nonce12[12], uint32_t initial_ctr = 1) noexcept {
        st[0]=0x61707865U; st[1]=0x3320646eU; st[2]=0x79622d32U; st[3]=0x6b206574U;
        for (int i = 0; i < 8; ++i) st[4+i] = load_le32(key + 4*i);
        st[12] = initial_ctr;
        st[13] = load_le32(nonce12 + 0);
        st[14] = load_le32(nonce12 + 4);
        st[15] = load_le32(nonce12 + 8);
        ctr = initial_ctr;
        pos = 64;
    }

    void block64(uint8_t out[64]) noexcept {
        uint32_t x[16], w[16];
        memcpy(x, st, 64); x[12] = ctr++;
        memcpy(w, x, 64);
        auto qr = [](uint32_t& a, uint32_t& b, uint32_t& c, uint32_t& d) {
            a+=b; d^=a; d=rotl32(d,16); c+=d; b^=c; b=rotl32(b,12);
            a+=b; d^=a; d=rotl32(d,8);  c+=d; b^=c; b=rotl32(b,7);
        };
        for (int r = 0; r < 10; ++r) {
            qr(w[0],w[4],w[8],w[12]);  qr(w[1],w[5],w[9],w[13]);
            qr(w[2],w[6],w[10],w[14]); qr(w[3],w[7],w[11],w[15]);
            qr(w[0],w[5],w[10],w[15]); qr(w[1],w[6],w[11],w[12]);
            qr(w[2],w[7],w[8],w[13]);  qr(w[3],w[4],w[9],w[14]);
        }
        for (int i = 0; i < 16; ++i) store_le32(out + 4*i, w[i] + x[i]);
        secure_zero(x, sizeof(x)); secure_zero(w, sizeof(w));
    }

    inline void next256(uint8_t out[32]) noexcept {
        if (pos >= 64) { block64(buf); pos = 0; }
        memcpy(out, buf + pos, 32);
        pos += 32;
    }
};

struct HmacDrbg256 {
    uint8_t K[32], V[32];
    ~HmacDrbg256() { secure_zero(K, sizeof(K)); secure_zero(V, sizeof(V)); }

    void seed(const uint8_t seed32[32], uint32_t stream_id) noexcept {
        memset(K, 0x00, 32);
        memset(V, 0x01, 32);
        uint8_t buf[32 + 1 + 32 + 4];
        memcpy(buf, V, 32); buf[32] = 0x00;
        memcpy(buf + 33, seed32, 32);
        store_le32(buf + 65, stream_id);
        hmac_sha256(K, 32, buf, sizeof(buf), K);
        hmac_sha256(K, 32, V, 32, V);
        memcpy(buf, V, 32); buf[32] = 0x01;
        hmac_sha256(K, 32, buf, sizeof(buf), K);
        hmac_sha256(K, 32, V, 32, V);
        secure_zero(buf, sizeof(buf));
    }
    inline void next256(uint8_t out[32]) noexcept {
        hmac_sha256(K, 32, V, 32, V);
        memcpy(out, V, 32);
    }
};

static bool verify_hash_and_chacha() {
    auto h = [](const string& s) {
        Sha256 sha; uint8_t out[32];
        sha.update(reinterpret_cast<const uint8_t*>(s.data()), s.size());
        sha.finalize(out); return Sha256::to_hex(out, 32);
    };
    bool sha_ok = h("") == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        && h("abc") == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        && h("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")
           == "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1";

    uint8_t mac[32];
    hmac_sha256(reinterpret_cast<const uint8_t*>("Jefe"), 4,
                reinterpret_cast<const uint8_t*>("what do ya want for nothing?"), 28, mac);
    bool hmac_ok = Sha256::to_hex(mac, 32)
        == "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843";

    // RFC 8439 §2.3.2 ChaCha20 block test vector (key=00..1f, nonce=00000009 0000004a 00000000, ctr=1)
    uint8_t key[32]; for (int i = 0; i < 32; ++i) key[i] = (uint8_t)i;
    uint8_t nonce[12] = {0x00,0x00,0x00,0x09, 0x00,0x00,0x00,0x4a, 0x00,0x00,0x00,0x00};
    ChaCha20NonceGen cc; cc.seed(key, nonce, 1);
    uint8_t blk[64]; cc.block64(blk);
    bool chacha_ok = Sha256::to_hex(blk, 16) == "10f1e7e4d13b5915500fdd1fa32071c4";
    return sha_ok && hmac_ok && chacha_ok;
}

// ============================================================================
// 2. MODE 1 PRIV-B FAST PHYSICAL SEEDER WITH ONLINE RCT/APT HEALTH TESTS
// ============================================================================
static constexpr size_t PRIV_B_FAST_SAMPLES_2X = 36528;
struct alignas(64) PrivateSlot { atomic<uint64_t> val; uint8_t pad[56]; };
static PrivateSlot priv_slots[NUM_THREADS];

struct HealthGateResult { bool passed; int retries; size_t rct_max_run; size_t apt_max_count; };

static HealthGateResult harvest_physical_seed256(int tid, uint8_t out_seed[32],
                                                 size_t samples = PRIV_B_FAST_SAMPLES_2X) {
    static constexpr size_t RCT_CUTOFF = 1143;
    static constexpr size_t APT_WINDOW = 512;
    static constexpr size_t APT_CUTOFF = 509;
    static constexpr int MAX_RETRIES = 4;

    vector<uint8_t> raw(samples);
    HealthGateResult res = {false, 0, 0, 0};

    for (int attempt = 0; attempt <= MAX_RETRIES; ++attempt) {
        uint64_t c0 = 0, pt = hw_cycle();
        for (size_t i = 0; i < samples; ++i) {
            c0++;
            priv_slots[tid & 7].val.store(c0, memory_order_relaxed);
            uint64_t now = hw_cycle();
            raw[i] = (uint8_t)((now - pt) & 0xFF);
            pt = now;
        }
        size_t run = 1, max_run = 1;
        for (size_t i = 1; i < samples; ++i) {
            if (raw[i] == raw[i - 1]) { if (++run > max_run) max_run = run; }
            else run = 1;
        }
        size_t max_apt = 0;
        for (size_t base = 0; base + APT_WINDOW <= samples; base += APT_WINDOW) {
            uint8_t ref = raw[base];
            size_t cnt = 1;
            for (size_t j = 1; j < APT_WINDOW; ++j) if (raw[base + j] == ref) cnt++;
            if (cnt > max_apt) max_apt = cnt;
        }
        res.rct_max_run = max_run; res.apt_max_count = max_apt; res.retries = attempt;
        if (max_run < RCT_CUTOFF && max_apt < APT_CUTOFF) {
            Sha256 sha; sha.update(raw.data(), raw.size()); sha.finalize(out_seed);
            secure_zero(raw.data(), raw.size());
            res.passed = true;
            return res;
        }
    }
    Sha256 sha; sha.update(raw.data(), raw.size()); sha.finalize(out_seed);
    secure_zero(raw.data(), raw.size());
    return res;
}

// ============================================================================
// 3. HARDENED CONSTANT-TIME 256/512-BIT BIGNUM KERNELS + MONTGOMERY CIOS
// ============================================================================
struct U256 { uint64_t d[4]; };
struct U512 { uint64_t d[8]; };

struct MontMod256 {
    U256 M;         // Odd 256-bit modulus
    U256 R2;        // 2^512 mod M
    uint64_t n0;    // -M^(-1) mod 2^64
};

// BN254 (alt_bn128) scalar field r (Groth16 / PLONK / Ethereum ZKP precompiles)
static constexpr MontMod256 MOD_BN254_R = {
    {{0x43e1f593f0000001ULL, 0x2833e84879b97091ULL, 0xb85045b68181585dULL, 0x30644e72e131a029ULL}},
    {{0x1bb8e645ae216da7ULL, 0x53fe3ab1e35c59e3ULL, 0x8c49833d53bb8085ULL, 0x0216d0b17f4e44a5ULL}},
    0xc2e1f593efffffffULL
};

// secp256k1 field prime p (full 256-bit modulus with MSB=1, exercises full carry path)
static constexpr MontMod256 MOD_SECP256K1_P = {
    {{0xfffffffefffffc2fULL, 0xffffffffffffffffULL, 0xffffffffffffffffULL, 0xffffffffffffffffULL}},
    {{0x000007a2000e90a1ULL, 0x0000000000000001ULL, 0x0000000000000000ULL, 0x0000000000000000ULL}},
    0xd838091dd2253531ULL
};

static inline bool u256_eq(const U256& a, const U256& b) noexcept {
    return ((a.d[0]^b.d[0]) | (a.d[1]^b.d[1]) | (a.d[2]^b.d[2]) | (a.d[3]^b.d[3])) == 0;
}
static inline bool u512_eq(const U512& a, const U512& b) noexcept {
    uint64_t x = 0;
    for (int i = 0; i < 8; ++i) x |= (a.d[i] ^ b.d[i]);
    return x == 0;
}
static inline void u256_cmov(U256& r, const U256& a, uint64_t flag) noexcept {
    uint64_t mask = ct_barrier_u64(0ULL - (ct_barrier_u64(flag) & 1ULL));
    uint64_t nmask = ct_barrier_u64(~mask);
    for (int i = 0; i < 4; ++i) r.d[i] = (r.d[i] & nmask) | (a.d[i] & mask);
}

// 1. Exact 256-bit addition with carry_out
static inline uint64_t u256_add(U256& r, const U256& a, const U256& b) noexcept {
    __uint128_t c = 0;
    for (int i = 0; i < 4; ++i) {
        c = (__uint128_t)a.d[i] + b.d[i] + c;
        r.d[i] = (uint64_t)c; c >>= 64;
    }
    return (uint64_t)c;
}

// 2. Branchless 256-bit subtraction with borrow_out (pure arithmetic, no ternary)
static inline uint64_t u256_sub(U256& r, const U256& a, const U256& b) noexcept {
    __uint128_t bw = 0;
    for (int i = 0; i < 4; ++i) {
        __uint128_t diff = (__uint128_t)a.d[i] - (__uint128_t)b.d[i] - bw;
        r.d[i] = (uint64_t)diff;
        bw = (uint64_t)(diff >> 127);
    }
    return (uint64_t)bw;
}

// 3. Exact 256x64 -> 320-bit multiplication
static inline uint64_t u256_mul64(U256& r, const U256& a, uint64_t b) noexcept {
    __uint128_t c = 0;
    for (int i = 0; i < 4; ++i) {
        c += (__uint128_t)a.d[i] * b;
        r.d[i] = (uint64_t)c; c >>= 64;
    }
    return (uint64_t)c;
}

// 4. Exact 256x256 -> 512-bit schoolbook multiplication (16 64x64 muls)
static inline void u256_mul256_exact(U512& r, const U256& a, const U256& b) noexcept {
    for (int i = 0; i < 8; ++i) r.d[i] = 0;
    for (int i = 0; i < 4; ++i) {
        __uint128_t c = 0;
        for (int j = 0; j < 4; ++j) {
            c += (__uint128_t)a.d[i] * b.d[j] + r.d[i + j];
            r.d[i + j] = (uint64_t)c; c >>= 64;
        }
        r.d[i + 4] = (uint64_t)c;
    }
}

// 5. Exact 256 -> 512-bit dedicated symmetric squaring (10 64x64 muls)
static inline void u256_sqr256_exact(U512& r, const U256& a) noexcept {
    uint64_t t[8] = {};
    __uint128_t p01 = (__uint128_t)a.d[0] * a.d[1];
    __uint128_t p02 = (__uint128_t)a.d[0] * a.d[2];
    __uint128_t p03 = (__uint128_t)a.d[0] * a.d[3];
    __uint128_t p12 = (__uint128_t)a.d[1] * a.d[2];
    __uint128_t p13 = (__uint128_t)a.d[1] * a.d[3];
    __uint128_t p23 = (__uint128_t)a.d[2] * a.d[3];

    __uint128_t c = (__uint128_t)(uint64_t)p01; t[1] = (uint64_t)c; c >>= 64;
    c += (__uint128_t)(uint64_t)(p01 >> 64) + (__uint128_t)(uint64_t)p02; t[2] = (uint64_t)c; c >>= 64;
    c += (__uint128_t)(uint64_t)(p02 >> 64) + (__uint128_t)(uint64_t)p03 + (__uint128_t)(uint64_t)p12; t[3] = (uint64_t)c; c >>= 64;
    c += (__uint128_t)(uint64_t)(p03 >> 64) + (__uint128_t)(uint64_t)(p12 >> 64) + (__uint128_t)(uint64_t)p13; t[4] = (uint64_t)c; c >>= 64;
    c += (__uint128_t)(uint64_t)(p13 >> 64) + (__uint128_t)(uint64_t)p23; t[5] = (uint64_t)c; c >>= 64;
    c += (__uint128_t)(uint64_t)(p23 >> 64); t[6] = (uint64_t)c; t[7] = (uint64_t)(c >> 64);

    t[7] = (t[7] << 1) | (t[6] >> 63);
    t[6] = (t[6] << 1) | (t[5] >> 63);
    t[5] = (t[5] << 1) | (t[4] >> 63);
    t[4] = (t[4] << 1) | (t[3] >> 63);
    t[3] = (t[3] << 1) | (t[2] >> 63);
    t[2] = (t[2] << 1) | (t[1] >> 63);
    t[1] = (t[1] << 1);

    __uint128_t d0 = (__uint128_t)a.d[0] * a.d[0];
    __uint128_t d1 = (__uint128_t)a.d[1] * a.d[1];
    __uint128_t d2 = (__uint128_t)a.d[2] * a.d[2];
    __uint128_t d3 = (__uint128_t)a.d[3] * a.d[3];

    r.d[0] = (uint64_t)d0;
    c = (__uint128_t)t[1] + (uint64_t)(d0 >> 64); r.d[1] = (uint64_t)c; c >>= 64;
    c += (__uint128_t)t[2] + (uint64_t)d1;        r.d[2] = (uint64_t)c; c >>= 64;
    c += (__uint128_t)t[3] + (uint64_t)(d1 >> 64);r.d[3] = (uint64_t)c; c >>= 64;
    c += (__uint128_t)t[4] + (uint64_t)d2;        r.d[4] = (uint64_t)c; c >>= 64;
    c += (__uint128_t)t[5] + (uint64_t)(d2 >> 64);r.d[5] = (uint64_t)c; c >>= 64;
    c += (__uint128_t)t[6] + (uint64_t)d3;        r.d[6] = (uint64_t)c; c >>= 64;
    c += (__uint128_t)t[7] + (uint64_t)(d3 >> 64);r.d[7] = (uint64_t)c;
}

// 6. Branchless Generic 256-bit Montgomery CIOS Multiplication:
//    Computes r = a * b * 2^(-256) mod M for ANY odd 256-bit modulus M (including MSB=1).
static inline void mont_mul_cios_256(U256& r, const U256& a, const U256& b, const MontMod256& mod) noexcept {
    uint64_t t[6] = {0, 0, 0, 0, 0, 0};
    for (int i = 0; i < 4; ++i) {
        // Multiply-accumulate a * b[i]
        __uint128_t c = 0;
        for (int j = 0; j < 4; ++j) {
            c += (__uint128_t)a.d[j] * b.d[i] + t[j];
            t[j] = (uint64_t)c; c >>= 64;
        }
        c += t[4];
        t[4] = (uint64_t)c;
        t[5] = (uint64_t)(c >> 64);

        // Montgomery reduction step: m = t[0] * n0 mod 2^64
        uint64_t m = t[0] * mod.n0;
        c = (__uint128_t)t[0] + (__uint128_t)m * mod.M.d[0];
        c >>= 64;
        for (int j = 1; j < 4; ++j) {
            c += (__uint128_t)t[j] + (__uint128_t)m * mod.M.d[j];
            t[j - 1] = (uint64_t)c; c >>= 64;
        }
        c += t[4];
        t[3] = (uint64_t)c;
        t[4] = t[5] + (uint64_t)(c >> 64);
        t[5] = 0;
    }
    // Branchless conditional subtraction of M (handles both t[4]==1 and t[0..3]>=M)
    U256 res = {{t[0], t[1], t[2], t[3]}}, sub;
    uint64_t bw = u256_sub(sub, res, mod.M);
    uint64_t do_sub = ct_barrier_u64(t[4] | (1ULL ^ bw));
    u256_cmov(res, sub, do_sub);
    r = res;
}

static inline void mont_to(U256& r, const U256& a, const MontMod256& mod) noexcept {
    mont_mul_cios_256(r, a, mod.R2, mod);
}
static inline void mont_from(U256& r, const U256& a, const MontMod256& mod) noexcept {
    static constexpr U256 ONE = {{1,0,0,0}};
    mont_mul_cios_256(r, a, ONE, mod);
}

// Reference mod-p reduction for secp256k1 (to cross-check mont_mul_cios_256 on secp256k1)
static void secp_ref_mul(U256& r, const U256& a, const U256& b) noexcept {
    U512 p; u256_mul256_exact(p, a, b);
    static constexpr uint64_t K = 0x1000003D1ULL;
    uint64_t s[5]; __uint128_t c = 0;
    for (int i = 0; i < 4; ++i) { c += (__uint128_t)p.d[i] + (__uint128_t)p.d[i+4]*K; s[i]=(uint64_t)c; c>>=64; }
    s[4] = (uint64_t)c;
    __uint128_t hi = (__uint128_t)s[4] * K;
    c = (__uint128_t)s[0] + (uint64_t)hi; r.d[0]=(uint64_t)c; c>>=64;
    c += (__uint128_t)s[1] + (uint64_t)(hi>>64); r.d[1]=(uint64_t)c; c>>=64;
    c += (__uint128_t)s[2]; r.d[2]=(uint64_t)c; c>>=64;
    c += (__uint128_t)s[3]; r.d[3]=(uint64_t)c; c>>=64;
    if (c) { U256 k_add = {{K,0,0,0}}; u256_add(r, r, k_add); }
    U256 sub; if (!u256_sub(sub, r, MOD_SECP256K1_P.M)) r = sub;
}

// ============================================================================
// 4. MANDATORY CRYPTOGRAPHIC & ARITHMETIC SELF-TESTS
// ============================================================================
static bool run_selftests(DualLog& log) {
    bool ok = true;
    bool h_ok = verify_hash_and_chacha();
    log << " [1] FIPS 180-4 SHA-256, RFC 2104 HMAC & RFC 8439 ChaCha20 : " << (h_ok ? "PASS" : "FAIL") << "\n";
    ok &= h_ok;

    // 2. Exhaustive edge cases + 10,000 random algebraic identities
    mt19937_64 rng(20261209ULL);
    auto rand256 = [&]() -> U256 { return {{rng(), rng(), rng(), rng()}}; };
    bool arith_ok = true;

    // Extremes: (2^256 - 1)^2 = 2^512 - 2^257 + 1
    U256 MAX256 = {{~0ULL, ~0ULL, ~0ULL, ~0ULL}};
    U256 ONE = {{1,0,0,0}}, ZERO = {{0,0,0,0}};
    U512 sq_max, mul_max;
    u256_sqr256_exact(sq_max, MAX256);
    u256_mul256_exact(mul_max, MAX256, MAX256);
    U512 exp_max = {{1ULL, 0ULL, 0ULL, 0ULL, ~0ULL - 1ULL, ~0ULL, ~0ULL, ~0ULL}};
    arith_ok &= u512_eq(sq_max, exp_max) && u512_eq(mul_max, exp_max);

    for (int t = 0; t < 10000 && arith_ok; ++t) {
        U256 a = (t == 0) ? ZERO : (t == 1) ? ONE : (t == 2) ? MAX256 : rand256();
        U256 b = (t == 0) ? MAX256 : (t == 1) ? MAX256 : rand256();
        U256 sum, back;
        uint64_t c = u256_add(sum, a, b);
        uint64_t bw = u256_sub(back, sum, b);
        if (c != bw || !u256_eq(back, a)) arith_ok = false;

        // mul64 vs mul256_exact
        uint64_t w = rng();
        U256 m64, wb = {{w, 0, 0, 0}};
        uint64_t c64 = u256_mul64(m64, a, w);
        U512 m256; u256_mul256_exact(m256, a, wb);
        if (m256.d[0]!=m64.d[0] || m256.d[1]!=m64.d[1] || m256.d[2]!=m64.d[2] || m256.d[3]!=m64.d[3] || m256.d[4]!=c64)
            arith_ok = false;

        // sqr256_exact == mul256_exact(a, a)
        U512 sq, mm;
        u256_sqr256_exact(sq, a);
        u256_mul256_exact(mm, a, a);
        if (!u512_eq(sq, mm)) arith_ok = false;

        // Commutativity: a*b == b*a
        U512 ab, ba;
        u256_mul256_exact(ab, a, b);
        u256_mul256_exact(ba, b, a);
        if (!u512_eq(ab, ba)) arith_ok = false;
    }
    log << " [2] Exact 256/512 Arithmetic (10,000 rand + extremes)     : " << (arith_ok ? "PASS" : "FAIL") << "\n";
    ok &= arith_ok;

    // 3. Montgomery CIOS verification on BN254 r (ZKP) AND secp256k1 p (MSB=1)
    bool mont_ok = true;
    auto check_mod = [&](const MontMod256& mod, bool cross_secp) {
        U256 m1, m2; u256_sub(m1, mod.M, ONE); u256_sub(m2, m1, ONE); // M-1, M-2
        U256 am, bm, pm, p_out;
        mont_to(am, m1, mod); mont_to(bm, m2, mod);
        mont_mul_cios_256(pm, am, bm, mod);
        mont_from(p_out, pm, mod);
        // (M-1)*(M-2) mod M == 2
        if (!u256_eq(p_out, {{2,0,0,0}})) mont_ok = false;

        // Round-trip & associativity/distributivity on 2,000 random field elements
        for (int t = 0; t < 2000 && mont_ok; ++t) {
            U256 x = rand256(), y = rand256(), z = rand256();
            // Reduce into [0, M)
            U256 tmp;
            while (!u256_sub(tmp, x, mod.M)) x = tmp;
            while (!u256_sub(tmp, y, mod.M)) y = tmp;
            while (!u256_sub(tmp, z, mod.M)) z = tmp;

            U256 xm, ym, zm, back, xy, yx, xy_z, x_yz;
            mont_to(xm, x, mod); mont_from(back, xm, mod);
            if (!u256_eq(back, x)) mont_ok = false;

            mont_to(ym, y, mod); mont_to(zm, z, mod);
            mont_mul_cios_256(xy, xm, ym, mod);
            mont_mul_cios_256(yx, ym, xm, mod);
            if (!u256_eq(xy, yx)) mont_ok = false;

            mont_mul_cios_256(xy_z, xy, zm, mod);
            U256 yz; mont_mul_cios_256(yz, ym, zm, mod);
            mont_mul_cios_256(x_yz, xm, yz, mod);
            if (!u256_eq(xy_z, x_yz)) mont_ok = false;

            if (cross_secp) {
                U256 out_m, out_ref;
                mont_from(out_m, xy, mod);
                secp_ref_mul(out_ref, x, y);
                if (!u256_eq(out_m, out_ref)) mont_ok = false;
            }
        }
    };
    check_mod(MOD_BN254_R, false);
    check_mod(MOD_SECP256K1_P, true);
    log << " [3] Montgomery CIOS (BN254 ZKP & secp256k1 cross-check)   : " << (mont_ok ? "PASS" : "FAIL") << "\n";
    ok &= mont_ok;
    return ok;
}

// ============================================================================
// 5. BENCHMARK HARNESS (31 INTERLEAVED REPS, EXACT 97.1% CI, RESTORED 8-CPU)
// ============================================================================
struct BenchItem {
    string name;
    size_t ops_per_thread;
    int kind;
};

static void run_suite(DualLog& log, int nt, int pin_core, const string& label,
                      const uint8_t master_seed[32]) {
    vector<BenchItem> items = {
        {"u256_add (exact + carry)",  400000, 0},
        {"u256_sub (branchless)",     400000, 1},
        {"u256_mul64 (256x64->320)",  300000, 2},
        {"u256_mul256 (512 exact)",   150000, 3},
        {"u256_sqr256 (10-mul sym)",  150000, 4},
        {"mont_cios (BN254 ZKP)",     100000, 5},
        {"mont_cios (secp256k1)",     100000, 6},
        {"ChaCha20-256 Nonce",        100000, 7},
        {"HMAC-SHA256 DRBG Nonce",     15000, 8}
    };
    const int E = (int)items.size();
    vector<vector<double>> rates(E);
    mt19937 order_rng(20261209U + (unsigned)(pin_core + 10) * 53U + (unsigned)nt);
    vector<int> order(E); for (int i = 0; i < E; ++i) order[i] = i;
    atomic<uint64_t> sink{0};

    for (int rep = 0; rep < REPS; ++rep) {
        shuffle(order.begin(), order.end(), order_rng);
        for (int e : order) {
            atomic<int> ready{0}; atomic<bool> go{false};
            vector<thread> tv;
            size_t nops = items[e].ops_per_thread;
            int kind = items[e].kind;
            for (int t = 0; t < nt; ++t) {
                tv.emplace_back([&, t, nops, kind, rep]() {
                    if (nt == 1 && pin_core >= 0) pin_current_thread(pin_core);
                    DitGuard dit;
                    U256 a = {{0x9A8B7C6D5E4F3A2BULL ^ (uint64_t)t, 0x1F2E3D4C5B6A7988ULL,
                               0x0EDCBA9876543211ULL, 0x1BCDEF1234567899ULL}};
                    U256 b = {{0x43e1f593f0000000ULL, 0x2833e84879b97090ULL,
                               0x185045b68181585dULL, 0x20644e72e131a029ULL}};
                    U512 p512;
                    uint8_t n12[12] = {}; store_le32(n12, (uint32_t)(t * 1000 + rep));
                    ChaCha20NonceGen cc; cc.seed(master_seed, n12, 1);
                    HmacDrbg256 drbg; drbg.seed(master_seed, (uint32_t)(t * 1000 + rep));
                    uint8_t n32[32];
                    uint64_t acc = 0;

                    ready.fetch_add(1, memory_order_release);
                    while (!go.load(memory_order_acquire)) {}

                    switch (kind) {
                        case 0:
                            for (size_t i = 0; i < nops; ++i) { acc += u256_add(a, a, b); }
                            break;
                        case 1:
                            for (size_t i = 0; i < nops; ++i) { acc += u256_sub(a, a, b); }
                            break;
                        case 2:
                            for (size_t i = 0; i < nops; ++i) { acc += u256_mul64(a, a, b.d[0] ^ i); }
                            break;
                        case 3:
                            for (size_t i = 0; i < nops; ++i) {
                                u256_mul256_exact(p512, a, b);
                                a.d[0] = p512.d[0] ^ p512.d[4]; a.d[1] = p512.d[1] ^ p512.d[5];
                                a.d[2] = p512.d[2] ^ p512.d[6]; a.d[3] = p512.d[3] ^ p512.d[7];
                            }
                            break;
                        case 4:
                            for (size_t i = 0; i < nops; ++i) {
                                u256_sqr256_exact(p512, a);
                                a.d[0] = p512.d[0] ^ p512.d[4]; a.d[1] = p512.d[1] ^ p512.d[5];
                                a.d[2] = p512.d[2] ^ p512.d[6]; a.d[3] = p512.d[3] ^ p512.d[7];
                            }
                            break;
                        case 5:
                            for (size_t i = 0; i < nops; ++i) { mont_mul_cios_256(a, a, b, MOD_BN254_R); }
                            break;
                        case 6:
                            for (size_t i = 0; i < nops; ++i) { mont_mul_cios_256(a, a, b, MOD_SECP256K1_P); }
                            break;
                        case 7:
                            for (size_t i = 0; i < nops; ++i) { cc.next256(n32); acc ^= n32[0]; }
                            break;
                        case 8:
                            for (size_t i = 0; i < nops; ++i) { drbg.next256(n32); acc ^= n32[0]; }
                            break;
                    }
                    secure_zero(n32, sizeof(n32));
                    sink.fetch_xor(acc ^ a.d[0], memory_order_relaxed);
                });
            }
            while (ready.load(memory_order_acquire) < nt) {}
            auto t0 = high_resolution_clock::now();
            go.store(true, memory_order_release);
            for (auto& th : tv) th.join();
            double secs = duration<double>(high_resolution_clock::now() - t0).count();
            rates[e].push_back((double)(nt * nops) / secs);
        }
    }

    log << "\n--- " << label << " (" << REPS << " interleaved reps, exact 97.1% CI, DIT="
        << (g_has_feat_dit ? "ON" : "N/A") << ") ---\n";
    log << "Kernel                     |    Median (M/s) |     97.1% CI (M/s)      | IQR (M/s) | ns/op\n";
    log << "---------------------------|-----------------|-------------------------|-----------|-------\n";
    for (int e = 0; e < E; ++e) {
        sort(rates[e].begin(), rates[e].end());
        double med = rates[e][REPS / 2] / 1e6;
        double lo  = rates[e][9] / 1e6;
        double hi  = rates[e][21] / 1e6;
        double iqr = (rates[e][23] - rates[e][7]) / 1e6;
        double ns_op = (1e9 * (double)nt) / rates[e][REPS / 2];
        log << left << setw(27) << items[e].name
            << "| " << right << setw(15) << fixed << setprecision(3) << med
            << " | [" << setw(10) << lo << ", " << setw(10) << hi << "]"
            << " | " << setw(9) << iqr
            << " | " << setw(6) << setprecision(1) << ns_op << "\n";
    }
    if (sink.load() == 0xDEAD) cout << "";
}

int main() {
    DualLog log;
    g_has_feat_dit = detect_arm64_dit();
    int hw_cores = (int)thread::hardware_concurrency();
    if (hw_cores <= 0) hw_cores = 8;

#ifdef __linux__
    cpu_set_t orig_mask; CPU_ZERO(&orig_mask);
    sched_getaffinity(0, sizeof(orig_mask), &orig_mask);
#endif

    string model = read_cmd_line("getprop ro.product.model");
    string soc   = read_cmd_line("getprop ro.soc.model");

    log << "================================================================================================\n";
    log << " HARDENED CONSTANT-TIME 256/512-BIT BIGNUM, MONTGOMERY CIOS & PHYSICAL NONCE ENGINE\n";
    log << " Timestamp: " << now_timestamp() << " | HW threads: " << hw_cores
#if defined(__aarch64__)
        << " | Arch: ARM64 | FEAT_DIT: " << (g_has_feat_dit ? "ENABLED" : "UNAVAILABLE") << "\n";
#else
        << " | Arch: x86-64 / Generic | FEAT_DIT: N/A\n";
#endif
    if (!model.empty() || !soc.empty())
        log << " Device: " << model << " | SoC: " << soc << "\n";
    log << "================================================================================================\n";

    if (!run_selftests(log)) {
        log << " [FATAL] Self-test FAILED. Aborting.\n";
        return 1;
    }

    uint8_t master_seed[32];
    auto ts0 = high_resolution_clock::now();
    HealthGateResult hg = harvest_physical_seed256(0, master_seed, PRIV_B_FAST_SAMPLES_2X);
    double seed_ms = duration<double, milli>(high_resolution_clock::now() - ts0).count();
    log << " [4] Mode 1 Physical Seed (" << PRIV_B_FAST_SAMPLES_2X << " samples, RCT/APT="
        << (hg.passed ? "PASS" : "WARN") << ", max_run=" << hg.rct_max_run
        << ", max_apt=" << hg.apt_max_count << "/512): "
        << fixed << setprecision(2) << seed_ms << " ms (seed redacted)\n";

    if (hw_cores >= 5) run_suite(log, 1, 4, "1-THREAD PINNED CORE 4", master_seed);
    if (hw_cores >= 8) run_suite(log, 1, 7, "1-THREAD PINNED CORE 7", master_seed);

#ifdef __linux__
    sched_setaffinity(0, sizeof(orig_mask), &orig_mask);
    cpu_set_t cur_mask; CPU_ZERO(&cur_mask);
    sched_getaffinity(0, sizeof(cur_mask), &cur_mask);
    log << "\n Available CPUs for 8-thread aggregate: " << CPU_COUNT(&cur_mask) << "\n";
#endif
    run_suite(log, NUM_THREADS, -1, "8-THREAD AGGREGATE (All Cores)", master_seed);

    secure_zero(master_seed, sizeof(master_seed));
    log << "================================================================================================\n";
    log << " Saved logs to: results_bignum_hardened.txt\n";
    log.flush_to_file("results_bignum_hardened.txt");
    return 0;
}
