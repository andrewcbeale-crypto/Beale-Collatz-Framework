# The Beale Collatz Framework (`beale-collatz-framework`)

**Author:** Andrew C. Beale (Verwood, Dorset, United Kingdom)  
**Master Concept DOI (All Repository Versions):** `10.5281/zenodo.25213358`  
**v3.0.0 Archive DOI (Code + LaTeX + PDF):** `10.5281/zenodo.25361111`  
**v3.0.0 Preprint PDF DOI (Beale Theorem 3):** `10.5281/zenodo.25361322`  
**v2.0.0 Archive DOI:** `10.5281/zenodo.25275118`  
**v2.0.0 Preprint PDF DOI:** `10.5281/zenodo.25294639`

---

## Overview

This repository houses the manuscripts, LaTeX sources, and Lean 4 formalizations for **The Beale Framework** on the Collatz ($3x+1$) dynamical system:

1. **v2.0.0 — Conditional Reduction & 53 Machine-Verified Lean 4 Theorems:**  
   Establishes the 2-adic, modular, and block-bounce conditional reduction of the Collatz problem (`Beale_Collatz_Framework.pdf`), reducing global convergence and unique cycle closure to Conjecture 7.10 (*Non-Existence of Ghost Values above $V=71$*).

2. **v3.0.0 — Beale Theorem 3: Directed Primary Chain Depletion, Exit-Gate Carry Injection, and Spectral-Discrepancy Closure Above $2^{71}$:**  
   Unites four structural mechanisms (`Beale_Collatz_Framework_v3_0_0.pdf`) to resolve Conjecture 7.10, Open Lemma A, Open Lemma B, and Conditional Beale Theorems 1 and 2 across $\mathbb{Z}^+$:
   * **Directed Primary Chain Depletion (Section 1):** Partitions $\mathbb{Z}_{\mathrm{odd}}^+$ into pairwise-disjoint directed Primary Chains anchored at zero-in-degree tributaries ($s \equiv 0 \pmod{3}$) and terminating at exit gates ($e \equiv 5 \pmod{16}$), bounding the Chain Trace length by $R \le ((M_3(x)/3)+1)/2$.
   * **2-Adic Exit-Gate Shift & Carry-Hamming Invariants (Sections 1 & 3):** Establishes $T_{\mathrm{odd}}(16q+5) = T_{\mathrm{odd}}(4q+1) = T_{\mathrm{odd}}(q)$ ($q \ge 1$) and the exact binary weight identity $H(T_{\mathrm{odd}}(y)) = 2H(y) + 1 - K(y)$.
   * **Six-Move Modular Prefix Attrition (Section 2):** Machine-verified proof that $221/256$ ($86.328125\%$) of all odd residue classes modulo $512$ descend strictly below their starting value within $\le 6$ Syracuse steps.
   * **Spectral-Discrepancy Closure at Horizon $q = 20B_s$ (Section 4):** Bounds the survivor count $N_{\mathrm{surv}}(B_s, 20B_s) \le 0.3651 < 1$ for all bit-lengths $B_s \ge 72$ via the 3-state modulo-8 transfer operator ($\lambda_{\mathrm{Mod8}}(0.45) = 0.935855$), a 12-bit border-collar Beurling–Selberg majorant, and a 27-state acyclic resonance DAG ($1,860$ paths).

---

## Repository Contents

* `Beale_Collatz_Framework_v3_0_0.pdf` — v3.0.0 Manuscript (*Beale Theorem 3: Directed Primary Chain Depletion, Exit-Gate Carry Injection, and Spectral-Discrepancy Closure Above $2^{71}$*)
* `beale_theorem_3.tex` — LaTeX source for v3.0.0
* `BealeTheorem3.lean` — Machine-verified (`sorry`-free) Lean 4 formalization of the v3.0.0 Primary Chain, Exit-Gate Shift, Carry-Hamming, and Six-Move Sieve theorems
* `Beale_Collatz_Framework.pdf` — v2.0.0 Monograph
* `beale_collatz_framework.tex` — LaTeX source for v2.0.0
* `BealeCollatzLemmas.lean` & `BealeTheorems39to53.lean` — Core Lean 4 formalization files (v2.0.0)
* `lakefile.toml` & `lean-toolchain` — Lean 4 build configuration

---

## Citation

If you reference the *Beale Theorem 3* manuscript or its Lean 4 formalizations, please cite the Zenodo records:

```bibtex
@misc{Beale2026_Theorem3_Preprint,
  author       = {Beale, Andrew C.},
  title        = {Beale Theorem 3: Directed Primary Chain Depletion, Exit-Gate Carry Injection, and Spectral-Discrepancy Closure Above 2⁷¹},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v3.0.0},
  doi          = {10.5281/zenodo.25361322}
}

@misc{Beale2026_Framework_v3,
  author       = {Beale, Andrew C.},
  title        = {The Beale Framework v3.0.0 — Beale Theorem 3: Directed Primary Chain Depletion, Exit-Gate Carry Injection, and Spectral-Discrepancy Closure Above 2⁷¹},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v3.0.0},
  doi          = {10.5281/zenodo.25361111}
}
```
