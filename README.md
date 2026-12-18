The Beale Framework (v4.1.2) — Conditional Collatz Reduction & Verification Suite

Author: Andrew C. Beale (Verwood, Dorset, United Kingdom)
Version: v4.1.2 (Critical Revision — Midpoint Fejér Kernel Repair)
Date: 18 December 2026
Base Formalization Archive: doi:10.5281/zenodo.25275118

Overview

The Beale Framework (v4.1.2) presents a conditional reduction of the Collatz dynamical system \(T_{\mathrm{odd}}(x) = (3x+1)/2^{v_2(3x+1)}\) combining:
1. Computational Base Floor (x₀ < 2⁷¹): External finite verification by D. Barina (Journal of Supercomputing 81, 2025).
2. Exact Modulo-1024 Six-Step Sieve: Eliminates 448/512 (87.50%) of odd residue classes modulo 1024 = 2¹⁰ within ≤ 6 accelerated odd steps for all x₀ > 1024.
3. Harmonic & Trigonometric Majorization: Analyzes the remaining 64 residue classes over horizon \(q = 20 B_s\) (\(B_s \ge 72\)) using Vaaler–Beurling–Selberg majorants and a midpoint-centered Fejér short-block kernel.
4. Explicit Scope Isolation: Global convergence follows conditionally upon Hypothesis 4.4 (uniform lower-shell and high-frequency spectral cancellation for all \(B_s \ge 72\)), which is isolated explicitly as a local hypothesis rather than a global axiom.

Key Revision in v4.1.2

• Proposition 4.3 Repair (Midpoint Re-Centering): Resolves the v4.1.1 left-anchored Fejér counterexample (\(w=5, j=3, M=4, F=\{0,2,4\}\)) by re-centering the Fejér triangle at the dyadic block midpoint t₀ = M/2 (\(\omega_c = 2^j + 1 + M\)), guaranteeing pointwise dominance \(2(1 - \vert{}t - M/2\vert{}/M) \ge 1\) across \([0, M-1]\) while preserving coarser-bin orthogonality modulo \(2^{w-j}\) and quadratic off-diagonal decay.
• Machine-Checked Formalization & Interval Audit: Formalizes the midpoint-centered majorization in Lean 4 (0 sorry, standard axioms only) and verifies the upper-shell tail enclosure (4.56 × 10⁻¹⁴ < 0.6385 for \(1905 \le P_q \le 2282\) at \(B_s = 72\)) via 50-digit mpmath.iv interval arithmetic.

Repository Contents


File	Description	Verification Status
Beale_Framework_v4_1_2.pdf
	Consolidated 6-page manuscript, independent referee audit ledger, Mod-1024 sieve certificate, and Appendices A–C.	Compiled & Audited
BealeFramework_v4_1_2_FejerMid.lean
	Standalone Lean 4 (v4.14.0 / Mathlib) formalization proving fejer_majorization_mid and proposition_4_3_charSum_majorization.	Verified (0 sorry, standard axioms)
BealeFramework_v4_1_2_IntervalAudit.ipynb
	Interactive Jupyter / Google Colab notebook running 50-digit mpmath.iv interval checks on the counterexample and upper shell.	Verified (PASS, < 4.56 × 10⁻¹⁴)
BealeFramework_v4_1_2_IntervalAudit.py
	Standalone Python script version of the certified mpmath.iv verification suite.	Verified


Reproducibility & Verification Instructions


1. Lean 4 Formalization Audit

• Toolchain: leanprover/lean4:v4.14.0 with Mathlib
• Online Check: Paste BealeFramework_v4_1_2_FejerMid.lean directly into the Lean 4 Web Editor.
• Local Build:bash
lake env lean BealeFramework_v4_1_2_FejerMid.lean
Use code with caution.
• Acceptance Criterion: Both #print axioms checks at the bottom of the file must output strictly standard Lean axioms with zero sorryAx:text
'BealeFramework.v4_1_2.fejer_majorization_mid' depends on axioms: [propext, Classical.choice, Quot.sound]
'BealeFramework.v4_1_2.proposition_4_3_charSum_majorization' depends on axioms: [propext, Classical.choice, Quot.sound]
Use code with caution.

2. Certified 50-Digit Interval Arithmetic Audit

• Requirements: Python 3.10+ and mpmath (pip install mpmath)
• Run Locally:bash
python BealeFramework_v4_1_2_IntervalAudit.py
Use code with caution.
• Expected Output:
	• Counterexample Check (w=5, j=3, M=4, F={0,2,4}): LHS = 3.0 <= RHS = 7.3065629649 (PASS)
	• Upper-Shell Tail (1905 <= P_q <= 2282 at B_s = 72, q = 1440): Certified interval supremum 4.55972e-14 < 0.6385

Remaining Open Problem (Hypothesis 4.4)

To upgrade this conditional reduction into an unconditional proof of global convergence for all x₀ ≥ 2⁷¹, two analytical obligations remain open:
1. Establishing uniform spectral cancellation bounds across the lower transition shell (\(1440 \le P_q \le 1904\)) and high-frequency regime valid for every \(B_s \ge 72\).
2. Connecting these uniform bounds quantitatively to the discrete survivor-count inequality \(N_{\mathrm{surv}} < 1 \implies N_{\mathrm{surv}} = 0\).

Citation

If referencing this revision or its formalization artifacts, please cite:
Beale, A. C. (2026). The Beale Framework: Consolidated Manuscript and Independent Technical Audit (v4.1.2). Verwood, Dorset, UK. Base Lean 4 Archive: doi:10.5281/zenodo.25275118.
