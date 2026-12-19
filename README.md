[![Lean 4 Build & Axiom Check](https://github.com/andrewcbeale-crypto/Beale-Collatz-Framework/actions/workflows/lean_build.yml/badge.svg)](https://github.com/andrewcbeale-crypto/Beale-Collatz-Framework/actions/workflows/lean_build.yml)

# The Beale Framework (v4.1.3) — Conditional Collatz Reduction & Verification Suite

- **Author:** Andrew C. Beale (Verwood, Dorset, United Kingdom)
- **Version:** v4.1.3 (Modular Four-Slice Certificate & Cloud-Verified Lean 4 Release)
- **Date:** 19 December 2026
- **Base Formalization Archive:** `doi:10.5281/zenodo.25275118`

---

## Overview

The Beale Framework (**v4.1.3**) presents a conditional reduction of the Collatz dynamical system $T_{\mathrm{odd}}(x) = (3x+1)/2^{\nu_2(3x+1)}$ combining:

1. **Computational Base Floor ($x_0 < 2^{71}$):** External finite verification by D. Barina (*Journal of Supercomputing* 81, 2025).
2. **Exact Modulo-1024 Six-Step Sieve:** Eliminates $448/512$ ($87.50\%$) of odd residue classes modulo $1024 = 2^{10}$ within $\le 6$ accelerated odd steps for all $x_0 > 1024$.
3. **Harmonic & Trigonometric Majorization:** Analyzes the remaining $64$ residue classes over horizon $q = 20\,B_s$ ($B_s \ge 72$) using Vaaler–Beurling–Selberg majorants, a midpoint-centered Fejér short-block kernel, and a modular four-slice rational budget ($< 1$).
4. **Explicit Scope Isolation:** Global convergence follows conditionally upon Slice 5 (`OrbitFejerCancel`, uniform lower-shell and high-frequency spectral cancellation for all $B_s \ge 72$), which is isolated explicitly as a local hypothesis rather than a global axiom.

---

## Key Revisions in v4.1.3 (Building on v4.1.2)

- **Modular Lean 4 Verification Suite (`0 sorry`, standard axioms only):** Decomposes the v4.1.3 analytical certificates into clean, independently verified Lean 4 / Mathlib modules (`BealeCollatzLemmas.lean`, `BealeCollatz/Definitions.lean`, `BealeCollatz/Modulo32Splitting.lean`, `BealeCollatz/LowMotifTransfer.lean`, `BealeCollatz/MarginGuardTube.lean`, and master driver `BealeFramework_v4_1_3.lean`).
- **Four-Slice Rational Budget Certificate (`master_four_slice_budget_lt_one`):** Machine-checked proof in Lean 4 that the combined upper-shell, low-motif transfer ($\lambda = 3/4$), and margin-guard ceiling budgets satisfy
  $$\frac{286}{10^{13}} + \frac{240}{2401} + \frac{1}{2000} + \frac{899}{1000} < 1$$
  for all $B_s \ge 72$.
- **Retained v4.1.2 Midpoint Fejér Re-Centering:** Preserves Proposition 4.3 (dyadic block midpoint $t_0 = M/2$, $\omega_c = 2^j + 1 + M$) and 50-digit `mpmath.iv` interval audit verification ($4.56 \times 10^{-14} < 0.6385$ for $1905 \le P_q \le 2282$ at $B_s = 72$).

---

## Repository Contents

| File | Description | Verification Status |
| :--- | :--- | :--- |
| `BealeFramework_v4_1_3.lean` | Master v4.1.3 Lean 4 driver importing all modular slices & `#print axioms` checks | Compiled & Audited (CI Passing) |
| `BealeCollatzLemmas.lean` | Core integer-power bounds, mod-64/mod-$2^{18}$ scar-trap & funnel lemmas (Theorems 1–17) | Compiled & Audited (CI Passing) |
| `BealeCollatz/Definitions.lean` | Core `collatzStep`, `InTransitionShell`, and trajectory predicates | Compiled & Audited (CI Passing) |
| `BealeCollatz/Modulo32Splitting.lean` | Exact residue splitting modulo 32 for $7 \pmod{16}$ and $23 \pmod{32}$ | Compiled & Audited (CI Passing) |
| `BealeCollatz/LowMotifTransfer.lean` | Entry floor $q \ge 45$ ($B_s \ge 72$) & $3\times 3$ transfer matrix eigenvector ($\lambda = 3/4$) | Compiled & Audited (CI Passing) |
| `BealeCollatz/MarginGuardTube.lean` | Last-violation pigeonhole anchor & four-slice rational budget certificate | Compiled & Audited (CI Passing) |
| `BealeFramework_v4_1_2_FejerMid.lean` | Standalone Lean 4 formalization of midpoint-centered Fejér majorization (Prop. 4.3) | Compiled & Audited |
| `BealeFramework_v4_1_2_IntervalAudit.ipynb` | Interactive Google Colab notebook running 50-digit `mpmath.iv` interval audit | Verified ($\text{PASS}, < 4.56 \times 10^{-14}$) |
| `Beale_Framework_v4_1_2.pdf` | Reference manuscript, referee audit ledger, Mod-1024 sieve certificate, and Appendices A–C | Archived (`doi:10.5281/zenodo.25275118`) |
