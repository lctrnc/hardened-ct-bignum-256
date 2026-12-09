// ============================================================================
// HARDENED CONSTANT-TIME 256/512-BIT BIGNUM, MONTGOMERY CIOS & DUDECT SUITE
// Version 5.0 — Unified Audited Build (Benchmarks + Zero-Dilution dudect)
// Author: Andres Sebastian Pirolo (ORCID: 0009-0004-3899-1222)
// Concept DOI: 10.5281/zenodo.19638185 (supersedes v1.0-v4.0)
// Companion Physical Seeder (NIST SP 800-90B v2.8): 10.5281/zenodo.19622897
// License: PolyForm Noncommercial License 1.0.0
//
// Single-binary design guarantees that the EXACT machine code audited by
// dudect (all kernels compiled with __attribute__((noinline))) is the exact
// machine code benchmarked and shipped.
//
// Compiles cleanly under both C++20 (-std=c++20) and C++17 (-std=c++17):
//   g++ -O3 -std=c++20 -pthread bignum_hardened_v5.cpp -o bignum_v5 && ./bignum_v5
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
#ifndef BENCH_REPS
#define BENCH_REPS 31
#endif
#ifndef DUDECT_SAMPLES_PER_CLASS
#define DUDECT_SAMPLES_PER_CLASS 20000
#endif
#ifndef DUDECT_BATCH_ARITH
#define DUDECT_BATCH_ARITH 256
#endif
#ifndef DUDECT_BATCH_CHACHA
#define DUDECT_BATCH_CHACHA 64
#endif
#ifndef DUDECT_PIN_CORE
#define DUDECT_PIN_CORE 4
#endif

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

template <typename T>
static inline void ct_clobber_obj(T& obj) noexcept {
#if defined(__GNUC__) || defined(__clang__)
    asm volatile("" : "+m"(obj) :: "memory");
#else
    (void)obj;
#endif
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

static inline uint64_t hw_ticks() noexcept {
#if defined(__aarch64__)
    uint64_t v; asm volatile("isb\n\tmrs %0, cntvct_el0" : "=r"(v) :: "memory"); return v;
#elif defined(__x86_64__)
    unsigned lo, hi; __asm__ __volatile__("lfence\n\trdtsc" : "=a"(lo), "=d"(hi) :: "memory");
    return ((uint64_t)hi << 32) | lo;
#else
    return (uint64_t)high_resolution_clock::now().time_since_epoch().count();
#endif
}

static inline uint64_t hw_freq_hz() noexcept {
#if defined(__aarch64__)
    uint64_t f; asm volatile("mrs %0, cntfrq_el0" : "=r"(f)); return f;
#else
    return 0;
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

static inline uint32_t rotl32(uint32_t x, int n) noexcept { return (x << n) | (x >> (32 - n)); }
static inline uint32_t rotr32(uint32_t x, int n) noexcept { return (x >> n) | (x << (32 - n)); }
static inline uint32_t load_le32(const uint8_t* p) noexcept {
    return (uint32_t)p[0] | ((uint32_t)p[1]<<8) | ((uint32_t)p[2]<<16) | ((uint32_t)p[3]<<24);
}
static inline void store_le32(uint8_t* p, uint32_t v) noexcept {
    p[0]=(uint8_t)v; p[1]=(uint8_t)(v>>8); p[2]=(uint8_t)(v>>16); p[3]=(uint8_t)(v>>24);
}

// ============================================================================
// 1. FIPS 180-4 SHA-256, RFC 2104 HMAC-SHA256 & RFC 8439 CHACHA20 (§2.3.2)
// ============================================================================
class Sha256 {
    uint32_t h[8];
    uint8_t buf[64];
    size_t buf_len;
    uint64_t total_bits;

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

// Audited ChaCha20 block function (exact same compiled code for bench & dudect)
__attribute__((noinline)) static void chacha20_block(const uint8_t key[32], const uint8_t nonce12[12],
                                                     uint32_t ctr, uint8_t out[64]) noexcept {
    uint32_t x[16], w[16];
    x[0]=0x61707865U; x[1]=0x3320646eU; x[2]=0x79622d32U; x[3]=0x6b206574U;
    for (int i = 0; i < 8; ++i) x[4+i] = load_le32(key + 4*i);
    x[12] = ctr;
    x[13] = load_le32(nonce12 + 0);
    x[14] = load_le32(nonce12 + 4);
    x[15] = load_le32(nonce12 + 8);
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

struct ChaCha20Stream {
    uint8_t key[32];
    uint8_t nonce12[12];
    uint32_t ctr = 1;
    uint8_t buf[64];
    int pos = 64;
    ~ChaCha20Stream() { secure_zero(key, sizeof(key)); secure_zero(buf, sizeof(buf)); }
    void seed(const uint8_t k[32], const uint8_t n[12], uint32_t c0 = 1) noexcept {
        memcpy(key, k, 32); memcpy(nonce12, n, 12); ctr = c0; pos = 64;
    }
    inline void next256(uint8_t out[32]) noexcept {
        if (pos >= 64) { chacha20_block(key, nonce12, ctr++, buf); pos = 0; }
        memcpy(out, buf + pos, 32);
        pos += 32;
    }
};

struct HmacDrbg256 {
    uint8_t K[32], V[32];
    ~HmacDrbg256() { secure_zero(K, sizeof(K)); secure_zero(V, sizeof(V)); }
    void seed(const uint8_t seed32[32], uint32_t stream_id) noexcept {
        memset(K, 0x00, 32); memset(V, 0x01, 32);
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

// ============================================================================
// 2. MODE 1 PRIV-B FAST PHYSICAL SEEDER WITH ONLINE RCT/APT HEALTH GATES
//    Assumed conservative min-entropy H = 0.0175 bits/sample -> RCT cutoff
//    C = 1 + ceil(20 / 0.0175) = 1143 (SP 800-90B §4.4.1, alpha = 2^-20);
//    36,528 samples yields >= 512 bits at H = 0.014 bits/sample (2x margin).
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
        uint64_t c0 = 0, pt = hw_ticks();
        for (size_t i = 0; i < samples; ++i) {
            c0++;
            priv_slots[tid & 7].val.store(c0, memory_order_relaxed);
            uint64_t now = hw_ticks();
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
// 3. AUDITED CONSTANT-TIME 256/512-BIT KERNELS (IDENTICAL FOR BENCH & DUDECT)
// ============================================================================
struct U256 { uint64_t d[4]; };
struct U512 { uint64_t d[8]; };
struct MontMod256 { U256 M; U256 R2; uint64_t n0; };

static constexpr MontMod256 MOD_BN254_R = {
    {{0x43e1f593f0000001ULL, 0x2833e84879b97091ULL, 0xb85045b68181585dULL, 0x30644e72e131a029ULL}},
    {{0x1bb8e645ae216da7ULL, 0x53fe3ab1e35c59e3ULL, 0x8c49833d53bb8085ULL, 0x0216d0b17f4e44a5ULL}},
    0xc2e1f593efffffffULL
};
static constexpr MontMod256 MOD_SECP256K1_P = {
    {{0xfffffffefffffc2fULL, 0xffffffffffffffffULL, 0xffffffffffffffffULL, 0xffffffffffffffffULL}},
    {{0x000007a2000e90a1ULL, 0x0000000000000001ULL, 0x0000000000000000ULL, 0x0000000000000000ULL}},
    0xd838091dd2253531ULL
};

static inline bool u256_eq(const U256& a, const U256& b) noexcept {
    return ((a.d[0]^b.d[0]) | (a.d[1]^b.d[1]) | (a.d[2]^b.d[2]) | (a.d[3]^b.d[3])) == 0;
}
static inline bool u512_eq(const U512& a, const U512& b) noexcept {
    uint64_t x = 0; for (int i = 0; i < 8; ++i) x |= (a.d[i] ^ b.d[i]); return x == 0;
}
static inline void u256_cmov(U256& r, const U256& a, uint64_t flag) noexcept {
    uint64_t mask = ct_barrier_u64(0ULL - (ct_barrier_u64(flag) & 1ULL));
    uint64_t nmask = ct_barrier_u64(~mask);
    for (int i = 0; i < 4; ++i) r.d[i] = (r.d[i] & nmask) | (a.d[i] & mask);
}

__attribute__((noinline)) static uint64_t u256_add(U256& r, const U256& a, const U256& b) noexcept {
    __uint128_t c = 0;
    for (int i = 0; i < 4; ++i) { c = (__uint128_t)a.d[i] + b.d[i] + c; r.d[i] = (uint64_t)c; c >>= 64; }
    return (uint64_t)c;
}

__attribute__((noinline)) static uint64_t u256_sub(U256& r, const U256& a, const U256& b) noexcept {
    __uint128_t bw = 0;
    for (int i = 0; i < 4; ++i) {
        __uint128_t diff = (__uint128_t)a.d[i] - (__uint128_t)b.d[i] - bw;
        r.d[i] = (uint64_t)diff;
        bw = (uint64_t)(diff >> 127);
    }
    return (uint64_t)bw;
}

__attribute__((noinline)) static uint64_t u256_mul64(U256& r, const U256& a, uint64_t b) noexcept {
    __uint128_t c = 0;
    for (int i = 0; i < 4; ++i) { c += (__uint128_t)a.d[i] * b; r.d[i] = (uint64_t)c; c >>= 64; }
    return (uint64_t)c;
}

// Positive control (variable-time): skips zero limbs
__attribute__((noinline)) static void u256_mul256_vartime(U512& r, const U256& a, const U256& b) noexcept {
    for (int i = 0; i < 8; ++i) r.d[i] = 0;
    for (int i = 0; i < 4; ++i) {
        if (a.d[i] == 0) continue;
        __uint128_t c = 0;
        for (int j = 0; j < 4; ++j) {
            c += (__uint128_t)a.d[i] * b.d[j] + r.d[i + j];
            r.d[i + j] = (uint64_t)c; c >>= 64;
        }
        r.d[i + 4] = (uint64_t)c;
    }
}

__attribute__((noinline)) static void u256_mul256_exact(U512& r, const U256& a, const U256& b) noexcept {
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

__attribute__((noinline)) static void u256_sqr256_exact(U512& r, const U256& a) noexcept {
    uint64_t t[8] = {};
    __uint128_t p01 = (__uint128_t)a.d[0]*a.d[1], p02 = (__uint128_t)a.d[0]*a.d[2], p03 = (__uint128_t)a.d[0]*a.d[3];
    __uint128_t p12 = (__uint128_t)a.d[1]*a.d[2], p13 = (__uint128_t)a.d[1]*a.d[3], p23 = (__uint128_t)a.d[2]*a.d[3];
    __uint128_t c = (__uint128_t)(uint64_t)p01; t[1] = (uint64_t)c; c >>= 64;
    c += (__uint128_t)(uint64_t)(p01>>64) + (__uint128_t)(uint64_t)p02; t[2] = (uint64_t)c; c >>= 64;
    c += (__uint128_t)(uint64_t)(p02>>64) + (__uint128_t)(uint64_t)p03 + (__uint128_t)(uint64_t)p12; t[3] = (uint64_t)c; c >>= 64;
    c += (__uint128_t)(uint64_t)(p03>>64) + (__uint128_t)(uint64_t)(p12>>64) + (__uint128_t)(uint64_t)p13; t[4] = (uint64_t)c; c >>= 64;
    c += (__uint128_t)(uint64_t)(p13>>64) + (__uint128_t)(uint64_t)p23; t[5] = (uint64_t)c; c >>= 64;
    c += (__uint128_t)(uint64_t)(p23>>64); t[6] = (uint64_t)c; t[7] = (uint64_t)(c >> 64);
    t[7]=(t[7]<<1)|(t[6]>>63); t[6]=(t[6]<<1)|(t[5]>>63); t[5]=(t[5]<<1)|(t[4]>>63);
    t[4]=(t[4]<<1)|(t[3]>>63); t[3]=(t[3]<<1)|(t[2]>>63); t[2]=(t[2]<<1)|(t[1]>>63); t[1]=(t[1]<<1);
    __uint128_t d0=(__uint128_t)a.d[0]*a.d[0], d1=(__uint128_t)a.d[1]*a.d[1], d2=(__uint128_t)a.d[2]*a.d[2], d3=(__uint128_t)a.d[3]*a.d[3];
    r.d[0] = (uint64_t)d0;
    c = (__uint128_t)t[1] + (uint64_t)(d0>>64); r.d[1]=(uint64_t)c; c>>=64;
    c += (__uint128_t)t[2] + (uint64_t)d1;      r.d[2]=(uint64_t)c; c>>=64;
    c += (__uint128_t)t[3] + (uint64_t)(d1>>64);r.d[3]=(uint64_t)c; c>>=64;
    c += (__uint128_t)t[4] + (uint64_t)d2;      r.d[4]=(uint64_t)c; c>>=64;
    c += (__uint128_t)t[5] + (uint64_t)(d2>>64);r.d[5]=(uint64_t)c; c>>=64;
    c += (__uint128_t)t[6] + (uint64_t)d3;      r.d[6]=(uint64_t)c; c>>=64;
    c += (__uint128_t)t[7] + (uint64_t)(d3>>64);r.d[7]=(uint64_t)c;
}

__attribute__((noinline)) static void mont_mul_cios_256(U256& r, const U256& a, const U256& b, const MontMod256& mod) noexcept {
    uint64_t t[6] = {0, 0, 0, 0, 0, 0};
    for (int i = 0; i < 4; ++i) {
        __uint128_t c = 0;
        for (int j = 0; j < 4; ++j) { c += (__uint128_t)a.d[j]*b.d[i] + t[j]; t[j]=(uint64_t)c; c>>=64; }
        c += t[4]; t[4]=(uint64_t)c; t[5]=(uint64_t)(c>>64);
        uint64_t m = t[0] * mod.n0;
        c = (__uint128_t)t[0] + (__uint128_t)m * mod.M.d[0]; c >>= 64;
        for (int j = 1; j < 4; ++j) { c += (__uint128_t)t[j] + (__uint128_t)m * mod.M.d[j]; t[j-1]=(uint64_t)c; c>>=64; }
        c += t[4]; t[3]=(uint64_t)c; t[4] = t[5] + (uint64_t)(c>>64); t[5] = 0;
    }
    U256 res = {{t[0], t[1], t[2], t[3]}}, sub;
    __uint128_t bw = 0;
    for (int i = 0; i < 4; ++i) {
        __uint128_t diff = (__uint128_t)res.d[i] - (__uint128_t)mod.M.d[i] - bw;
        sub.d[i] = (uint64_t)diff;
        bw = (uint64_t)(diff >> 127);
    }
    uint64_t do_sub = ct_barrier_u64(t[4] | (1ULL ^ (uint64_t)bw));
    u256_cmov(res, sub, do_sub);
    r = res;
}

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
// 4. MANDATORY STARTUP SELF-TESTS
// ============================================================================
static bool run_selftests(DualLog& log) {
    bool ok = true;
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
    bool hmac_ok = Sha256::to_hex(mac, 32) == "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843";
    uint8_t key[32]; for (int i = 0; i < 32; ++i) key[i] = (uint8_t)i;
    uint8_t n12[12] = {0x00,0x00,0x00,0x09, 0x00,0x00,0x00,0x4a, 0x00,0x00,0x00,0x00};
    uint8_t blk[64]; chacha20_block(key, n12, 1, blk);
    bool cc_ok = Sha256::to_hex(blk, 16) == "10f1e7e4d13b5915500fdd1fa32071c4";
    bool h_ok = sha_ok && hmac_ok && cc_ok;
    log << " [1] FIPS 180-4 SHA-256, RFC 2104 HMAC & RFC 8439 §2.3.2 ChaCha20 : " << (h_ok ? "PASS" : "FAIL") << "\n";
    ok &= h_ok;

    mt19937_64 rng(20261209ULL);
    auto rand256 = [&]() -> U256 { return {{rng(), rng(), rng(), rng()}}; };
    U256 MAX256 = {{~0ULL, ~0ULL, ~0ULL, ~0ULL}}, ONE = {{1,0,0,0}}, ZERO = {{0,0,0,0}};
    U512 sq_max, mul_max, vt_max;
    u256_sqr256_exact(sq_max, MAX256);
    u256_mul256_exact(mul_max, MAX256, MAX256);
    u256_mul256_vartime(vt_max, MAX256, MAX256);
    U512 exp_max = {{1ULL, 0ULL, 0ULL, 0ULL, ~0ULL - 1ULL, ~0ULL, ~0ULL, ~0ULL}};
    bool arith_ok = u512_eq(sq_max, exp_max) && u512_eq(mul_max, exp_max) && u512_eq(vt_max, exp_max);
    for (int t = 0; t < 10000 && arith_ok; ++t) {
        U256 a = (t == 0) ? ZERO : (t == 1) ? ONE : (t == 2) ? MAX256 : rand256();
        U256 b = (t == 0) ? MAX256 : (t == 1) ? MAX256 : rand256();
        U256 sum, back;
        uint64_t c = u256_add(sum, a, b), bw = u256_sub(back, sum, b);
        if (c != bw || !u256_eq(back, a)) arith_ok = false;
        uint64_t w = rng(); U256 m64, wb = {{w,0,0,0}};
        uint64_t c64 = u256_mul64(m64, a, w);
        U512 m256; u256_mul256_exact(m256, a, wb);
        if (m256.d[0]!=m64.d[0] || m256.d[1]!=m64.d[1] || m256.d[2]!=m64.d[2] || m256.d[3]!=m64.d[3] || m256.d[4]!=c64)
            arith_ok = false;
        U512 sq, mm, ab, ba;
        u256_sqr256_exact(sq, a); u256_mul256_exact(mm, a, a);
        u256_mul256_exact(ab, a, b); u256_mul256_exact(ba, b, a);
        if (!u512_eq(sq, mm) || !u512_eq(ab, ba)) arith_ok = false;
    }
    log << " [2] Exact 256/512 Arithmetic (10,000 rand + extreme limbs)        : " << (arith_ok ? "PASS" : "FAIL") << "\n";
    ok &= arith_ok;

    bool mont_ok = true;
    auto check_mod = [&](const MontMod256& mod, bool cross_secp) {
        U256 m1, m2, am, bm, pm, out;
        u256_sub(m1, mod.M, ONE); u256_sub(m2, m1, ONE);
        mont_mul_cios_256(am, m1, mod.R2, mod);
        mont_mul_cios_256(bm, m2, mod.R2, mod);
        mont_mul_cios_256(pm, am, bm, mod);
        mont_mul_cios_256(out, pm, ONE, mod);
        if (!u256_eq(out, {{2,0,0,0}})) mont_ok = false;
        for (int t = 0; t < 2000 && mont_ok; ++t) {
            U256 x = rand256(), y = rand256(), z = rand256(), tmp;
            while (!u256_sub(tmp, x, mod.M)) x = tmp;
            while (!u256_sub(tmp, y, mod.M)) y = tmp;
            while (!u256_sub(tmp, z, mod.M)) z = tmp;
            U256 xm, ym, zm, back, xy, yx, xy_z, yz, x_yz;
            mont_mul_cios_256(xm, x, mod.R2, mod); mont_mul_cios_256(back, xm, ONE, mod);
            if (!u256_eq(back, x)) mont_ok = false;
            mont_mul_cios_256(ym, y, mod.R2, mod); mont_mul_cios_256(zm, z, mod.R2, mod);
            mont_mul_cios_256(xy, xm, ym, mod); mont_mul_cios_256(yx, ym, xm, mod);
            if (!u256_eq(xy, yx)) mont_ok = false;
            mont_mul_cios_256(xy_z, xy, zm, mod); mont_mul_cios_256(yz, ym, zm, mod);
            mont_mul_cios_256(x_yz, xm, yz, mod);
            if (!u256_eq(xy_z, x_yz)) mont_ok = false;
            if (cross_secp) {
                U256 out_m, out_ref; mont_mul_cios_256(out_m, xy, ONE, mod); secp_ref_mul(out_ref, x, y);
                if (!u256_eq(out_m, out_ref)) mont_ok = false;
            }
        }
    };
    check_mod(MOD_BN254_R, false);
    check_mod(MOD_SECP256K1_P, true);
    log << " [3] Montgomery CIOS (BN254 ZKP & secp256k1 2,000-case cross-check): " << (mont_ok ? "PASS" : "FAIL") << "\n";
    ok &= mont_ok;
    return ok;
}

// ============================================================================
// 5. BENCHMARK SUITE (DEPENDENT-CHAIN LATENCY ON EXACT SAME NOINLINE KERNELS)
// ============================================================================
struct BenchItem { string name; size_t ops_per_thread; int kind; };

static void run_bench_suite(DualLog& log, int nt, int pin_core, const string& label,
                            const uint8_t master_seed[32]) {
    vector<BenchItem> items = {
        {"u256_add (exact + carry)",  400000, 0},
        {"u256_sub (branchless)",     400000, 1},
        {"u256_mul64 (256x64->320)",  300000, 2},
        {"u256_mul256 (512 exact)",   150000, 3},
        {"u256_sqr256 (10-mul sym)",  150000, 4},
        {"mont_cios (BN254 ZKP)",     100000, 5},
        {"mont_cios (secp256k1)",     100000, 6},
        {"ChaCha20-256 Stream",       100000, 7},
        {"HMAC-SHA256 DRBG Stream",    15000, 8}
    };
    const int E = (int)items.size();
    vector<vector<double>> rates(E);
    mt19937 order_rng(20261209U + (unsigned)(pin_core + 10) * 53U + (unsigned)nt);
    vector<int> order(E); for (int i = 0; i < E; ++i) order[i] = i;
    atomic<uint64_t> sink{0};

    for (int rep = 0; rep < BENCH_REPS; ++rep) {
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
                    ChaCha20Stream cc; cc.seed(master_seed, n12, 1);
                    HmacDrbg256 drbg; drbg.seed(master_seed, (uint32_t)(t * 1000 + rep));
                    uint8_t n32[32]; uint64_t acc = 0;

                    ready.fetch_add(1, memory_order_release);
                    while (!go.load(memory_order_acquire)) {}

                    switch (kind) {
                        case 0: for (size_t i = 0; i < nops; ++i) acc += u256_add(a, a, b); break;
                        case 1: for (size_t i = 0; i < nops; ++i) acc += u256_sub(a, a, b); break;
                        case 2: for (size_t i = 0; i < nops; ++i) acc += u256_mul64(a, a, b.d[0] ^ i); break;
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
                        case 5: for (size_t i = 0; i < nops; ++i) mont_mul_cios_256(a, a, b, MOD_BN254_R); break;
                        case 6: for (size_t i = 0; i < nops; ++i) mont_mul_cios_256(a, a, b, MOD_SECP256K1_P); break;
                        case 7: for (size_t i = 0; i < nops; ++i) { cc.next256(n32); acc ^= n32[0]; } break;
                        case 8: for (size_t i = 0; i < nops; ++i) { drbg.next256(n32); acc ^= n32[0]; } break;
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

    int lo_idx = (BENCH_REPS >= 31) ? 9 : 0;
    int hi_idx = (BENCH_REPS >= 31) ? 21 : (BENCH_REPS - 1);
    int q1_idx = (BENCH_REPS >= 31) ? 7 : 0;
    int q3_idx = (BENCH_REPS >= 31) ? 23 : (BENCH_REPS - 1);

    log << "\n--- " << label << " (" << BENCH_REPS << " interleaved reps, exact 97.1% CI, DIT="
        << (g_has_feat_dit ? "ON" : "N/A") << ", dependent-chain latency) ---\n";
    log << "Kernel                     |    Median (M/s) |     97.1% CI (M/s)      | IQR (M/s) | ns/op\n";
    log << "---------------------------|-----------------|-------------------------|-----------|-------\n";
    for (int e = 0; e < E; ++e) {
        sort(rates[e].begin(), rates[e].end());
        double med = rates[e][BENCH_REPS / 2] / 1e6;
        double lo  = rates[e][lo_idx] / 1e6;
        double hi  = rates[e][hi_idx] / 1e6;
        double iqr = (rates[e][q3_idx] - rates[e][q1_idx]) / 1e6;
        double ns_op = (1e9 * (double)nt) / rates[e][BENCH_REPS / 2];
        log << left << setw(27) << items[e].name
            << "| " << right << setw(15) << fixed << setprecision(3) << med
            << " | [" << setw(10) << lo << ", " << setw(10) << hi << "]"
            << " | " << setw(9) << iqr
            << " | " << setw(6) << setprecision(1) << ns_op << "\n";
    }
    if (sink.load() == 0xDEAD) cout << "";
}

// ============================================================================
// 6. ZERO-DILUTION UNIFIED-PATH DUDECT AUDIT (ALL TESTS N=20,000/CLASS = 40,000)
// ============================================================================
struct Welford {
    double n = 0.0, mean = 0.0, m2 = 0.0;
    inline void push(double x) noexcept { n += 1.0; double d = x - mean; mean += d / n; m2 += d * (x - mean); }
    inline double var() const noexcept { return (n > 1.0) ? (m2 / (n - 1.0)) : 0.0; }
};
static double welch_t(const Welford& a, const Welford& b) noexcept {
    if (a.n < 2.0 || b.n < 2.0) return 0.0;
    double denom = sqrt(a.var() / a.n + b.var() / b.n);
    return (denom == 0.0) ? 0.0 : (a.mean - b.mean) / denom;
}

static void report_dudect(DualLog& log, const string& title, int batch,
                          const vector<uint8_t>& cls, const vector<uint64_t>& ticks,
                          bool expect_leak = false) {
    const size_t total = ticks.size();
    vector<uint64_t> sorted_all = ticks;
    sort(sorted_all.begin(), sorted_all.end());
    const double pcts[] = { 0.50, 0.75, 0.90, 0.95, 0.99, 1.00 };
    double max_abs_t = 0.0, t_raw = 0.0, worst_pct = 1.00, m0_95 = 0.0, m1_95 = 0.0;

    for (double p : pcts) {
        uint64_t cutoff = sorted_all[min(total - 1, (size_t)(p * (double)(total - 1)))];
        Welford w0, w1;
        for (size_t i = 0; i < total; ++i) {
            if (ticks[i] <= cutoff) {
                if (cls[i] == 0) w0.push((double)ticks[i]);
                else             w1.push((double)ticks[i]);
            }
        }
        double tv = welch_t(w0, w1);
        if (p == 1.00) t_raw = tv;
        if (p == 0.95) { m0_95 = w0.mean; m1_95 = w1.mean; }
        if (fabs(tv) > max_abs_t) { max_abs_t = fabs(tv); worst_pct = p; }
    }

    bool leaked = (max_abs_t > 4.5);
    string verdict = expect_leak ? (leaked ? "LEAK DETECTED (Control OK)" : "NO LEAK (Control FAIL!)")
                                 : (leaked ? "LEAK DETECTED (FAIL)"       : "NO LEAK DETECTED (PASS)");
    log << left << setw(38) << title
        << " | B=" << right << setw(3) << batch
        << " | max|t|=" << setw(8) << fixed << setprecision(2) << max_abs_t
        << " (p" << setw(3) << (int)(worst_pct * 100) << ")"
        << " | raw t=" << setw(7) << setprecision(2) << t_raw
        << " | m0/m1(p95)=" << setw(6) << setprecision(1) << m0_95
        << "/" << setw(6) << m1_95
        << " | " << verdict << "\n";
}

static void run_dudect_suite(DualLog& log) {
    thread worker([&]() {
        bool pinned = pin_current_thread(DUDECT_PIN_CORE);
        uint64_t freq = hw_freq_hz();
        const size_t N = DUDECT_SAMPLES_PER_CLASS;
        const size_t TOT = 2 * N;

        log << "\n[B] ZERO-DILUTION UNIFIED-PATH DUDECT AUDIT (SAME NOINLINE KERNELS AS BENCHMARK)\n";
        log << " Samples/class: " << N << " (" << TOT << " interleaved traces for ALL tests [T0]-[T5])\n";
        log << " Pinned Core: " << DUDECT_PIN_CORE << (pinned ? " (OK)" : " (no)")
            << " | Timer: " << freq << " Hz | FEAT_DIT: " << (g_has_feat_dit ? "ENABLED" : "N/A") << "\n";
        log << " Threshold: |t| <= 4.5 (first-order Welch's t across 6 crops, no multiple-comparisons adjustment)\n";
        log << "------------------------------------------------------------------------------------------------------------------------\n";

        mt19937_64 rng(20261209ULL);
        auto rand256 = [&]() -> U256 { return {{rng(), rng(), rng(), rng()}}; };
        auto rand_mod = [&](const U256& M) -> U256 {
            U256 x = rand256(), tmp;
            while (!u256_sub(tmp, x, M)) x = tmp;
            return x;
        };
        auto make_cls = [&](size_t tot) {
            vector<uint8_t> c(tot);
            for (size_t i = 0; i < tot / 2; ++i) { c[2*i] = 0; c[2*i+1] = 1; }
            shuffle(c.begin(), c.end(), rng);
            return c;
        };

        U256 ZERO = {{0,0,0,0}}, ONE = {{1,0,0,0}};
        U256 BN_MAX   = {{0x43e1f593f0000000ULL, 0x2833e84879b97091ULL, 0xb85045b68181585dULL, 0x30644e72e131a029ULL}};
        U256 SECP_MAX = {{0xfffffffefffffc2eULL, 0xffffffffffffffffULL, 0xffffffffffffffffULL, 0xffffffffffffffffULL}};
        uint8_t zero_n12[12] = {};
        volatile uint64_t sink = 0;

        // [T0] Positive Control: mul_var (0 vs rand), N=20,000/class (TOT=40,000)
        {
            auto cls = make_cls(TOT);
            vector<U256> in_a(TOT), in_b(TOT);
            for (size_t i = 0; i < TOT; ++i) { in_a[i] = (cls[i] == 0) ? ZERO : rand256(); in_b[i] = rand256(); }
            vector<uint64_t> ticks(TOT);
            for (size_t i = 0; i < 200; ++i) { U512 p; u256_mul256_vartime(p, in_a[i], in_b[i]); sink = sink ^ p.d[0]; }
            for (size_t i = 0; i < TOT; ++i) {
                U256 a = in_a[i], b = in_b[i]; U512 p; uint64_t acc = 0;
                uint64_t t0 = hw_ticks();
                for (int k = 0; k < DUDECT_BATCH_ARITH; ++k) {
                    ct_clobber_obj(a);
                    u256_mul256_vartime(p, a, b);
                    acc ^= p.d[0] ^ p.d[4];
                }
                uint64_t t1 = hw_ticks();
                ticks[i] = t1 - t0; sink = sink ^ acc;
            }
            report_dudect(log, "[T0] Control: mul_var (0 vs rand)", DUDECT_BATCH_ARITH, cls, ticks, true);
        }

        {
            DitGuard dit;

            // [T1] mul256_exact: 0 vs rand (non-mutating, all 256 calls see exact 0)
            {
                auto cls = make_cls(TOT);
                vector<U256> in_a(TOT), in_b(TOT);
                for (size_t i = 0; i < TOT; ++i) { in_a[i] = (cls[i] == 0) ? ZERO : rand256(); in_b[i] = rand256(); }
                vector<uint64_t> ticks(TOT);
                for (size_t i = 0; i < 200; ++i) { U512 p; u256_mul256_exact(p, in_a[i], in_b[i]); sink = sink ^ p.d[0]; }
                for (size_t i = 0; i < TOT; ++i) {
                    U256 a = in_a[i], b = in_b[i]; U512 p; uint64_t acc = 0;
                    uint64_t t0 = hw_ticks();
                    for (int k = 0; k < DUDECT_BATCH_ARITH; ++k) {
                        ct_clobber_obj(a);
                        u256_mul256_exact(p, a, b);
                        acc ^= p.d[0] ^ p.d[4];
                    }
                    uint64_t t1 = hw_ticks();
                    ticks[i] = t1 - t0; sink = sink ^ acc;
                }
                report_dudect(log, "[T1] mul256_exact: 0 vs rand", DUDECT_BATCH_ARITH, cls, ticks);
            }

            // [T2] sqr256_exact (10-mul): 1 vs rand (non-mutating, all 256 calls see exact 1)
            {
                auto cls = make_cls(TOT);
                vector<U256> in_a(TOT);
                for (size_t i = 0; i < TOT; ++i) { in_a[i] = (cls[i] == 0) ? ONE : rand256(); }
                vector<uint64_t> ticks(TOT);
                for (size_t i = 0; i < 200; ++i) { U512 p; u256_sqr256_exact(p, in_a[i]); sink = sink ^ p.d[0]; }
                for (size_t i = 0; i < TOT; ++i) {
                    U256 a = in_a[i]; U512 p; uint64_t acc = 0;
                    uint64_t t0 = hw_ticks();
                    for (int k = 0; k < DUDECT_BATCH_ARITH; ++k) {
                        ct_clobber_obj(a);
                        u256_sqr256_exact(p, a);
                        acc ^= p.d[0] ^ p.d[4];
                    }
                    uint64_t t1 = hw_ticks();
                    ticks[i] = t1 - t0; sink = sink ^ acc;
                }
                report_dudect(log, "[T2] sqr256_exact (10-mul): 1 vs rand", DUDECT_BATCH_ARITH, cls, ticks);
            }

            // [T3] mont_cios (BN254): M-1 vs rand (ZERO DILUTION: separate r)
            {
                auto cls = make_cls(TOT);
                vector<U256> in_a(TOT), in_b(TOT);
                for (size_t i = 0; i < TOT; ++i) {
                    in_a[i] = (cls[i] == 0) ? BN_MAX : rand_mod(MOD_BN254_R.M);
                    in_b[i] = (cls[i] == 0) ? BN_MAX : rand_mod(MOD_BN254_R.M);
                }
                vector<uint64_t> ticks(TOT);
                for (size_t i = 0; i < 200; ++i) { U256 r; mont_mul_cios_256(r, in_a[i], in_b[i], MOD_BN254_R); sink = sink ^ r.d[0]; }
                for (size_t i = 0; i < TOT; ++i) {
                    U256 a = in_a[i], b = in_b[i], r; uint64_t acc = 0;
                    uint64_t t0 = hw_ticks();
                    for (int k = 0; k < DUDECT_BATCH_ARITH; ++k) {
                        ct_clobber_obj(a);
                        mont_mul_cios_256(r, a, b, MOD_BN254_R);
                        acc ^= r.d[0];
                    }
                    uint64_t t1 = hw_ticks();
                    ticks[i] = t1 - t0; sink = sink ^ acc;
                }
                report_dudect(log, "[T3] mont_cios (BN254): M-1 vs rand", DUDECT_BATCH_ARITH, cls, ticks);
            }

            // [T4] mont_cios (secp256k1 MSB=1): p-1 vs rand (ZERO DILUTION: separate r)
            {
                auto cls = make_cls(TOT);
                vector<U256> in_a(TOT), in_b(TOT);
                for (size_t i = 0; i < TOT; ++i) {
                    in_a[i] = (cls[i] == 0) ? SECP_MAX : rand_mod(MOD_SECP256K1_P.M);
                    in_b[i] = (cls[i] == 0) ? SECP_MAX : rand_mod(MOD_SECP256K1_P.M);
                }
                vector<uint64_t> ticks(TOT);
                for (size_t i = 0; i < 200; ++i) { U256 r; mont_mul_cios_256(r, in_a[i], in_b[i], MOD_SECP256K1_P); sink = sink ^ r.d[0]; }
                for (size_t i = 0; i < TOT; ++i) {
                    U256 a = in_a[i], b = in_b[i], r; uint64_t acc = 0;
                    uint64_t t0 = hw_ticks();
                    for (int k = 0; k < DUDECT_BATCH_ARITH; ++k) {
                        ct_clobber_obj(a);
                        mont_mul_cios_256(r, a, b, MOD_SECP256K1_P);
                        acc ^= r.d[0];
                    }
                    uint64_t t1 = hw_ticks();
                    ticks[i] = t1 - t0; sink = sink ^ acc;
                }
                report_dudect(log, "[T4] mont_cios (secp256k1): p-1 vs rnd", DUDECT_BATCH_ARITH, cls, ticks);
            }

            // [T5] ChaCha20-256 Block: 0-key vs rand keys, N=20,000/class (TOT=40,000), B=64 blocks
            {
                auto cls = make_cls(TOT);
                vector<uint8_t> keys(TOT * 32, 0);
                for (size_t i = 0; i < TOT; ++i) {
                    if (cls[i] == 1) for (int c = 0; c < 32; ++c) keys[i*32 + c] = (uint8_t)(rng() & 0xFF);
                }
                vector<uint64_t> ticks(TOT);
                for (size_t i = 0; i < 200; ++i) { uint8_t o[64]; chacha20_block(&keys[i*32], zero_n12, (uint32_t)i, o); sink = sink ^ o[0]; }
                for (size_t i = 0; i < TOT; ++i) {
                    uint8_t key[32]; memcpy(key, &keys[i*32], 32);
                    uint8_t out[64]; uint64_t acc = 0;
                    uint64_t t0 = hw_ticks();
                    for (int k = 0; k < DUDECT_BATCH_CHACHA; ++k) {
                        chacha20_block(key, zero_n12, (uint32_t)(i + k), out);
                        acc ^= out[0];
                    }
                    uint64_t t1 = hw_ticks();
                    ticks[i] = t1 - t0; sink = sink ^ acc;
                }
                report_dudect(log, "[T5] ChaCha20-256: 0-key vs rand", DUDECT_BATCH_CHACHA, cls, ticks);
            }
        }
        log << " dudect sink=" << hex << sink << dec << "\n";
    });
    worker.join();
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

    log << "========================================================================================================================\n";
    log << " HARDENED CONSTANT-TIME 256/512-BIT BIGNUM, MONTGOMERY CIOS & DUDECT UNIFIED SUITE (v5.0)\n";
    log << " Concept DOI: 10.5281/zenodo.19638185 | Compiler: "
#if defined(__clang__)
        << "Clang " << __clang_version__
#elif defined(__GNUC__)
        << "GCC " << __VERSION__
#else
        << "Unknown"
#endif
        << " | C++ std: " << __cplusplus << "\n";
    log << " Timestamp: " << now_timestamp() << " | HW threads: " << hw_cores
#if defined(__aarch64__)
        << " | Arch: ARM64 | FEAT_DIT: " << (g_has_feat_dit ? "ENABLED" : "UNAVAILABLE") << "\n";
#else
        << " | Arch: x86-64 / Generic | FEAT_DIT: N/A\n";
#endif
    if (!model.empty() || !soc.empty())
        log << " Device: " << model << " | SoC: " << soc << "\n";
    log << "========================================================================================================================\n";

    if (!run_selftests(log)) {
        log << " [FATAL] Self-test FAILED. Aborting.\n";
        return 1;
    }

    uint8_t master_seed[32];
    auto ts0 = high_resolution_clock::now();
    HealthGateResult hg = harvest_physical_seed256(0, master_seed, PRIV_B_FAST_SAMPLES_2X);
    double seed_ms = duration<double, milli>(high_resolution_clock::now() - ts0).count();
    log << " [4] Mode 1 Physical Seed (" << PRIV_B_FAST_SAMPLES_2X << " samples, H_assumed=0.0175 b/samp, RCT/APT="
        << (hg.passed ? "PASS" : "WARN") << ", max_run=" << hg.rct_max_run
        << ", max_apt=" << hg.apt_max_count << "/512): "
        << fixed << setprecision(2) << seed_ms << " ms (seed redacted)\n";

    log << "\n[A] BENCHMARKS ON AUDITED NOINLINE KERNELS (1T Core 4, 1T Core 7, 8T Aggregate)\n";
    if (hw_cores >= 5) run_bench_suite(log, 1, 4, "1-THREAD PINNED CORE 4", master_seed);
    if (hw_cores >= 8) run_bench_suite(log, 1, 7, "1-THREAD PINNED CORE 7", master_seed);

#ifdef __linux__
    sched_setaffinity(0, sizeof(orig_mask), &orig_mask);
    cpu_set_t cur_mask; CPU_ZERO(&cur_mask);
    sched_getaffinity(0, sizeof(cur_mask), &cur_mask);
    log << "\n Available CPUs for 8-thread aggregate: " << CPU_COUNT(&cur_mask) << "\n";
#endif
    run_bench_suite(log, NUM_THREADS, -1, "8-THREAD AGGREGATE (All Cores)", master_seed);

    run_dudect_suite(log);

    secure_zero(master_seed, sizeof(master_seed));
    log << "========================================================================================================================\n";
    log << " Saved logs to: results_bignum_v5_unified.txt\n";
    log.flush_to_file("results_bignum_v5_unified.txt");
    return 0;
}
