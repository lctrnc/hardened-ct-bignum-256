# Hardened Constant-Time 256/512-Bit Bignum & Montgomery CIOS Engine (v5.0)

**Author:** Andrés Sebastián Pirolo (ORCID: [0009-0004-3899-1222](https://orcid.org/0009-0004-3899-1222))  
**Concept DOI (Zenodo — Supersedes v1.0–v4.0):** [10.5281/zenodo.19638185](https://doi.org/10.5281/zenodo.19638185)  
**Companion Hardened ECDSA:** [10.5281/zenodo.24964109](https://doi.org/10.5281/zenodo.24964109) ([secp256k1-hardened-ct-ecdsa](https://github.com/lctrnc/secp256k1-hardened-ct-ecdsa))  
**Companion Physical Seeder (NIST SP 800-90B v2.8):** [10.5281/zenodo.19622897](https://doi.org/10.5281/zenodo.19622897) ([mesi-user-space-seeder-90b](https://github.com/lctrnc/mesi-user-space-seeder-90b))  
**Date:** December 9, 2026

## Dual Licensing
* **Manuscripts (`.pdf`, `.tex`, archived on Zenodo):** Creative Commons Attribution-NonCommercial-NoDerivatives 4.0 International (**CC BY-NC-ND 4.0**).
* **Source Code & Verbatim Logs (this repository):** **PolyForm Noncommercial License 1.0.0** *(commercial inquiries: `lctrnc1@gmail.com`)*.

---

## Verified Empirical Results (`SM-F971B` / `SM8850`, `clang 23.1.0 -O3`)

1. **Independent Correctness Self-Tests (6/6 PASS):** 20,000 randomized + extreme-limb cases against independent 32-bit and bit-serial references (`mul256`, `sqr256`, `mul64`, `add`/`sub`, BN254 `r` and `secp256k1` `p` Montgomery CIOS) plus RFC 8439 §2.3.2 ChaCha20 vector.
2. **Non-Chaining First- & Second-Order `dudect` Audit v3 (18/18 Kernel Tests PASS):**
   * `N = 20,000` traces/class × `256` ops/trace, `3` independent repeats, 1st & 2nd order Welch's $t$-test across 6 crops (`|t| <= 4.5`), positive controls (`14,788–19,208`), A/A negative controls (`0.16–2.36`), and explicit `MDE80` (`0.046–0.954 ns/op`).
   * **`FEAT_DIT = OFF`:** 9/9 PASS (`max|t| <= 2.63`).
   * **`FEAT_DIT = ON` (`PSTATE.DIT=1 CONFIRMED`):** 9/9 PASS (`max|t| <= 2.52`).
3. **Isolated Dependent-Chain Throughput (`FEAT_DIT=ENABLED`, 31 interleaved reps, exact 97.1% CI):**
   * **`u256_mul256` (512-bit exact):** `186.52 M ops/s` (Core 7, `5.4 ns`) | **`391.12 M ops/s`** (8 threads)
   * **`u256_sqr256` (10-mul symmetric):** `216.49 M ops/s` (Core 7, `4.6 ns`) | **`496.32 M ops/s`** (8 threads)
   * **`mont_cios` (BN254 ZKP):** `55.29 M ops/s` (Core 7, `18.1 ns`) | **`153.03 M ops/s`** (8 threads)
   * **`mont_cios` (`secp256k1`):** `55.36 M ops/s` (Core 7, `18.1 ns`) | **`148.34 M ops/s`** (8 threads)
   * **`ChaCha20-256` Stream:** `20.65 M/s` (Core 7) | **`69.56 M/s`** (8 threads)
   * **`HMAC-SHA256 DRBG` Stream:** `0.95 M/s` (Core 7) | **`4.14 M/s`** (8 threads)

## Changelog (v1.0–v4.0 → v5.0)
Supersedes v1.0–v4.0 (`10.5281/zenodo.19638185`): withdraws the confounded `26.6M/s` "physical ceiling", LLL overclaim, and unmeasured AVX-512 projections; replaces `bc4.cxx` quarter-square with verified 10-mul symmetric squaring and generic branchless Montgomery CIOS; adds conditioned RFC 8439 ChaCha20 / HMAC-DRBG streams, 20,000-case independent reference tests, and 18/18 first-/second-order `dudect` audits.

## Build & Reproduce
```bash
g++ -O3 -std=c++20 -pthread bignum_hardened_v5.cpp -o bignum_v5 && ./bignum_v5
```
