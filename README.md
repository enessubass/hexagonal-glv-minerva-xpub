# Hexagonal-Eisenstein Lattice Reduction for Zero-Address-Reuse `xpub` 2D GLV-Minerva Attacks on `libsecp256k1`

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0%20(24%20theorems%2C%200%20sorry)-blue.svg)](lean4/LibsecpVoronoiRecentered.lean)
[![Zero Mathlib](https://img.shields.io/badge/Axioms-0%20custom%20(8%20zero--axiom)-brightgreen.svg)](lean4/AuditAxioms.lean)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

Self-contained publication artifact accompanying the paper:
> **"Hexagonal-Eisenstein Lattice Reduction for Zero-Address-Reuse `xpub` 2D GLV-Minerva Attacks on `libsecp256k1`"** ([`paper/paper.pdf`](paper/paper.pdf))

---

## Responsible Disclosure Notice

**Upstream `bitcoin-core/secp256k1` is NOT vulnerable to timing attacks.** Production `libsecp256k1` uses strictly constant-time GLV scalar multiplication alongside RFC 6979 deterministic nonces (verified in real Apple M1 `cntvct_el0` hardware TVLA over 200,000 signatures: constant-time GLV achieves $|t| \le 2.19 < 4.5$, whereas non-constant-time GLV leaks at $|t| = 38.53$ while passing 1D TVLA with $|t| \le 1.31$). This repository provides a concrete cryptanalytic, geometric, and formal-verification audit benchmark demonstrating why **zero address reuse does not protect an exposed BIP-32 `xpub` (or Taproot / Silent Payments wallet) if the underlying GLV scalar multiplier leaks 2D limb timing or sign bits**.

---

## Headline Results (All Exact from `data/metrics.json`)

### 1. Exact 100,000-Nonce Audit of Real `bitcoin/src/secp256k1` (`scalar_impl.h` + `scalar_4x64_impl.h`)

Using verbatim `bitcoin/src/secp256k1` constants (`lambda, a1, b1, a2, b2, minus_b1, minus_b2, g1, g2`) and 384-bit shift-rounding (`secp256k1_scalar_mul_shift_var(..., 384)`):

- **Exact Sign Convention:** `r1 + r2 * lambda ≡ k (mod n)` $\implies$ Eisenstein norm $N(k_1, k_2) = k_1^2 - k_1 k_2 + k_2^2$ and conjugate hexagonal Gram matrix $G_- = \begin{pmatrix} 2 & -1 \\ -1 & 2 \end{pmatrix}$ ($\det = 3 < 4$).
- **Exact Identity with Babai Rounding:** `100,000 / 100,000` (`100.000%`), unconditional Babai parallelogram correlation $\operatorname{Corr}(k_1, k_2) = +0.03877$ (theory $+0.03591$), overlapping exact hexagonal Voronoi on `83,470 / 100,000` (`83.47%`).
- **Exact Coincidence Theorem in the $b \ge 2$ Attack Region:**
  - Inside the $b \ge 2$ box ($\max(\operatorname{bitlen}|k_1|, \operatorname{bitlen}|k_2|) \le 126$): **`24,595 / 24,595` (`100.000%`)** exact match (`Corr = +0.00083` $\implies$ Euclidean $I_2$ optimal for pure box leakage).
  - Inside the $b \ge 2$ Eisenstein disk ($N(k_1, k_2) \le T$, $P = 0.06069$): **`6,069 / 6,069` (`100.000%`)** exact match with **`Corr = +0.48370`** and **`R_sq / R_hex = 1.14223`**.

### 2. 60 Live 256-Bit `secp256k1` + Zero-Address-Reuse BIP-32 `xpub` Benchmarks

All 60 full BKZ runs use real `libsecp256k1` splits, strictly distinct BIP-32 non-hardened child addresses (**zero address reuse**), public-only solver inputs, and independent verification `[d_rec]G == P_master` AND `d_rec == d_master_true` (1D HNP `xpub` sanity baseline: `2/2` PASS):

| Scenario (`libsecp256k1` + `xpub`) | `b` (`2b` bits, Pool) | Regime | `M` (`dim`) | `N_pool` | Covolume Gain $(2/\sqrt{3})^M$ | 1D Minerva | Square-2D GLV | **Hexagonal / `adaptive_hex`** | Avg Time / Gap | Methods (10 trials) |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| **6.0-Bit Robust** | `3.0` (`6.0` b, `1/64`) | Pure Unrecentered | `90` (`182`) | `5,760` | **`419,028×`** | `0/10` | `1/10` (`10%`) | **`7/10` (`70%`)** | `58.5 s` / `-0.339` | `1×BKZ-30, 6×BKZ-38` |
| **5.0-Bit Kill-Switch** | `2.5` (`5.0` b, `1/32`) | Pure Unrecentered | `84` (`170`) | `2,688` | `176,778×` | — | — | **`0/10` (`0%`)** | `34.4 s` / `-0.963` | `10×FAIL@34` (Honest Wall) |
| **5.0-Bit Recentered** | `2.5` (`5.0` b, `1/32`) | **Albrecht–Heninger** | `66` (`134`) | `2,112` | `13,273×` | `0/10` | `9/10` (`90%`) | **`10/10` (`100%`)** | **`17.2 s`** / `-0.104` | `5×BKZ-15, 2×BKZ-22, 3×BKZ-28` |
| **4.0-Bit Recentered** | `2.0` (`4.0` b, `1/16`) | **Albrecht–Heninger** | `74` (`150`) | `1,184` | `41,950×` | `0/10` | — | **`4/10` (`40%`)** | **`39.4 s`** / `-0.327` | `1×BKZ-24, 3×BKZ-32` |

- **7× Advantage at Unrecentered 6.0 Bits:** Hexagonal-2D recovers **7/10 (70%)** vs Square-2D **1/10 (10%)** on identical pools and identical `BKZ-38` budgets.
- **Quadrant-Adaptive Fisher-Optimal Recentering (`adaptive_hex`):** Albrecht–Heninger 2D recentering yields **`+2.2117` bits/sig** geometric-mean gain: same-sign $120^\circ$ arcs ($2/3$ of sigs, $\operatorname{Corr} \approx 0.00$) use Euclidean $I_2$, while opposite-sign $60^\circ$ arcs ($1/3$ of sigs, $\operatorname{Corr} \approx +0.43$) use Hexagonal $L_{\text{hex}}$ (`10.3×` variance shrinkage).

### 3. Machine-Checked Lean 4.36.0 Proofs (`lean4/`)

- **Zero Mathlib, `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms.**
- **24 public theorems** in [`lean4/LibsecpVoronoiRecentered.lean`](lean4/LibsecpVoronoiRecentered.lean) audited via [`lean4/AuditAxioms.lean`](lean4/AuditAxioms.lean) (`8` theorems with literally `0` axioms via `rfl`/`decide` certifying `bitcoin/src/secp256k1` `scalar_impl.h` constants, plus `16` using only standard core axioms), complementing 24 foundational companion theorems (`48` total).

---

## Repository Structure

```text
repo5_hexagonal_glv_minerva_xpub/
├── README.md
├── LICENSE                                  # MIT License
├── Makefile                                 # `make lean`, `make paper`, `make benchmark`, `make verify`
├── .github/workflows/ci.yml                 # Lean 4.36.0 + Tectonic LaTeX CI
├── data/
│   └── metrics.json                         # Exact 100k audit + 60-trial 256-bit BKZ benchmark telemetry
├── lean4/
│   ├── lakefile.toml
│   ├── lean-toolchain                       # leanprover/lean4:v4.36.0
│   ├── LibsecpVoronoiRecentered.lean        # 24 machine-checked public theorems (0 Mathlib, 0 sorry)
│   └── AuditAxioms.lean                     # #print axioms audit across all 24/24 theorems
├── sage/
│   └── libsecp_voronoi_and_recentered.sage  # Reproducible 100k audit + 60-run 256-bit SageMath/fpylll suite
└── paper/
    ├── paper.tex                            # IACR TCHES/CHES-style manuscript (LaTeX + TikZ/pgfplots)
    ├── references.bib                       # Complete BibTeX bibliography
    └── paper.pdf                            # Pre-compiled camera-ready PDF (0 errors, 0 ??)
```

---

## Quick Reproduction

### 1. Verify Lean 4.36.0 Proofs & Axiom Audit
```bash
make lean
```
Expected: `Build completed successfully (7 jobs)` with all 24 theorems passing `#print axioms` (8 with zero axioms, 16 with standard Lean core axioms only).

### 2. Compile the Academic Paper (`paper/paper.pdf`)
```bash
make paper
```
Requires [`tectonic`](https://tectonic-typesetting.github.io/) (or standard `pdflatex` + `bibtex`).

### 3. Re-Run the 100k Audit + 60-Trial 256-Bit Benchmarks (SageMath + `fpylll`)
```bash
make benchmark
```
Runs the full 100,000-nonce `libsecp256k1` audit and 60 parallel BKZ trials (~4.5 minutes on a 10-core Apple M1 Pro) and removes any temporary `.sage.py` artifact automatically.

---

## License

Released under the [MIT License](LICENSE).
