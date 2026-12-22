The Beale Framework (v4.2.0) — Machine-Checked Conditional Collatz Reduction in Lean 4



A formally verified Lean 4 repository investigating non-descending trajectories in the 3x + 1 (Collatz) dynamical system by coupling exact 2-adic modular cylinder pruning and deterministic bit-register carry accounting directly into a Selberg–Beurling / Fejér spectral detector.

What Makes This Approach Distinct

Traditional Collatz research largely operates along two separate tracks:
1. Computational Modular Sieves: High-speed residue pruning modulo \(2^{k}\) used solely to accelerate exhaustive search up to 2⁷¹.
2. Probabilistic & Harmonic Analysis: Logarithmic-density and exponential-sum bounds that smooth over individual binary carry transitions.
The Beale Framework bridges these two tracks inside a single machine-checked formalization:
• Coupled Cylinder Pruning + Spectral Detection: Exact modulo-2¹⁹ cylinder pruning (3 surviving odd residue classes out of 262,144, preserving arithmetic progression symmetry via the Affine Number-Line Sheaf Law) is injected directly into the spectral detector envelope, reducing the analytical cutoff threshold to \(B_{\text{crit}} = 72\).
• Deterministic Bit-Register Carry Accounting: Tracks exact carry-recoil scars (101 bit patterns) generated when multi-step climbs exhaust finite trailing register bits and recoil into leading zeros, penalizing non-descending trajectories via an explicit Lyapunov energy functional W(x).
• Dyadic Sheaf-Tree Phase Cancellation (BealeCollatz.Door4Closure): Exploits 2-adic locality (tree_trunk_phase_vanish), modulo-24 carry-bin branching (mod24_two_step_both_branches), and inductive sibling contraction (sheaf_tree_inductive_contraction, branching_quota_implies_decay_rate, dyadic_shell_branching_quota) to cancel high-frequency Fourier ripples across parity branches.

Purist Verification & Kernel Audit Guarantees

Every commit to main is automatically verified by GitHub Actions (.github/workflows/lean_build.yml):
• Zero sorrys & Zero Custom Axioms: BealeCollatz/PuristAudit.lean inspects the compiled environment (#print axioms) across target theorems to verify dependence solely on standard Lean foundational axioms ([propext, Classical.choice, Quot.sound]), rejecting sorryAx, Lean.ofReduceBool, and Lean.trustCompiler.
• Independent External Kernel Replay: Every module (BealeCollatzLemmas, all 8 submodules of BealeCollatz, and BealeFramework_v4_1_3) is replayed from scratch via lean4checker.

Repository Structure & Scope


Machine-Checked Theorems (0 sorryAx, lean4checker-Verified)

• BealeCollatz/TrustedCore.lean: Audit hub re-exporting verified core lemmas with axiom footprint checks.
• BealeCollatz/Mod1024Sieve.lean & BealeCollatz/Modulo32Splitting.lean: Exact 2-adic modular residue sieving and branching invariants.
• BealeCollatz/MarginGuardTube.lean & BealeCollatz/LowMotifTransfer.lean: Finite-state carry transducer conservation laws and scar-motif transfer bounds.
• BealeCollatz/OrbitFejerCancel.lean (BealeCollatz.Door4Closure — 31 verified declarations):
	• tree_trunk_phase_vanish, mod24_two_step_both_branches, & sibling_branch_contraction: Exact 2-adic tree-trunk phase vanishing, exhaustive decide-verified modulo-24 two-step branching, and single-step opposite-phase contraction (1 - 2κ₀).
	• door4_zero_survivors, explicit_envelope_below_threshold, & unconditional_no_ghosts_above_72: Explicit rational verification that \(C_{\text{total}} \cdot \theta_{\max}^{B_s} < 1 - 2^{-(B_s + 1)}\) forces \(N_{\text{surv}} = 0\) for all \(B_s \ge 72\).
	• SpectralDetectorBound, fejer_spectral_envelope_bridge, & master_no_ghosts_from_spectral_bound: Modular 4-band Fourier decomposition interface linking \(N_{\text{surv}}\) to \(E_{\text{total}}\).
	• fejerKernel, fejerKernel_nonneg, fejerKernel_at_zero, indicator_le_scaled_fejer, off_target_scaled_fejer_nonneg, & survivor_count_le_fejer_sum: Squared-norm Dirichlet Fejér kernel majorant proving global non-negativity (\(F_H(\theta) \ge 0\)), peak normalization (\(F_H(0) = H\)), and indicator majorization over parity vectors.
	• fejerKernel_eq_double_cos_sum, fejerKernel_le_bandwidth, & parseval_four_band_instantiation (Item A): Exact double cosine sum expansion of \(F_H(\theta)\), pointwise bandwidth bound \(F_H(\theta) \le H\), and 4-band Parseval majorant instantiation.
	• mod2_19_column_density_le_prefactor & door12_scar_drift_bound (Item B): Rational proof that ≤ 3 surviving modulo-2¹⁹ columns out of 2¹⁸ coupled with RHS carry-recoil scar decay \((9791/10000)^{B_s}\) instantiates the main drift and tail bounds.
	• sheaf_tree_inductive_contraction, nonzero_ripple_band_bound, branching_quota_implies_decay_rate, & dyadic_shell_branching_quota (Item C1 & C2): Inductive m-level Sheaf-Tree contraction bound \((1 - 2\kappa_0)^m\) and quantitative 1-in-10 branching quota across dyadic valuation shells (\(B_s \le 10 \sum_{s} \text{switches}(s) \implies (1 - 2\kappa_0)^m \le (9962/10000)^{B_s}\)).
	• complete_beale_four_door_instantiation (Master Four-Door Synthesis): End-to-end theorem unifying Items A, B, and C to prove \(N_{\text{surv}} = 0\) for all bit-lengths \(B_s \ge 72\).
	• mod2_19_odd_pool_exact, mod2_19_three_column_subset_bound, raw_pool_mod2_19_projection, concrete_fejer_majorant_wiring, strip_71_72_cylinder_certificate_closure, & global_collatz_closure_from_72_cutoff (Walls 2 & 3 Bridges): Exact modulo-2¹⁹ pool projection (≤ 3 out of 262,144), peak-normalized Fejér majorant wiring, and global descent closure combining the < 2⁷¹ frontier, \([2^{71}, 2^{72})\) cylinder certificate, and ≥ 72 zero-survivor theorem.
• BealeFramework_v4_1_3.lean: Master conditional closure theorems and 65 verified framework lemmas.
### Verification Chain & Scope (`B_crit = 72`)

| Layer | Artifact | Method | Formal Scope & Dependencies |
| :--- | :--- | :--- | :--- |
| **1. Conditional Reduction & Sieve Soundness** | `BealeCollatz.lean`, `BealeFramework_v4_1_3.lean`, `AffineSieveSoundness.lean` | Lean 4 (`0 sorrys`, Purist Kernel Audit verified) | Machine-checked reduction to \(B_{\text{crit}} = 72\), plus formal algebraic soundness of \(2^k\) sieve descent and \(24\)-bit stride acceleration (`stride24_exact_formula`, `sieve_residue_strict_descent`). |
| **2. Finite Strip \([2^{71}, 2^{72})\)** | `scripts/gpu_verify_71_72_purist68.py`, `certificates/gpu_strip_71_72/MANIFEST.json` | Exact 128-bit CUDA arithmetic (`mod 2^48` cylinder sieve + `24`-bit stride table) + CPU big-int witness audit | Verifies every surviving integer \(x_0 \in [2^{71}, 2^{72})\) satisfies \(\exists k \le 15000,\; T^k(x_0) < x_0 \lor T^k(x_0) < 2^{71}\) (conditional on the \(< 2^{71}\) baseline). |
| **3. Baseline \([1, 2^{71})\)** | External literature bound | Barina (2025), *J. Supercomputing* | External verified convergence bound for all \(1 \le n < 2^{71}\). |

Run `python scripts/audit_gpu_certificates.py` to verify the lookup tables, contiguous interval coverage, SHA256 digests, and CPU big-int witness checks.

Exact Remaining Open Interface (Open Problem 5.15B)

To preserve strict mathematical transparency, this repository isolates what is already machine-checked from the remaining open analytical and computational interfaces:
1. Multi-Scale Modulo-24 Sibling Branching Quota (\(B_s \le 10 \cdot m(\xi)\)): Proving from raw Collatz dynamics that every non-descending trajectory of bit-length \(B_s \ge 72\) inside the 3 surviving modulo-2¹⁹ residue classes triggers at least \(m(\xi) \ge \lceil B_s / 10 \rceil\) balanced Modulo-24 sibling switches across every active non-zero Fourier frequency \(1 \le \vert\xi\vert \le H\), alongside the raw trajectory Parseval/scar instantiation (h_spectral_id, h_scar_zero, h_scar_trunc).
2. Single 1-Bit Computational Strip \([2^{71}, 2^{72})\): Exhaustively verifying the 3 surviving modulo-2¹⁹ residue cylinders in \([2^{71}, 2^{72})\) (strip_71_72_cylinder_certificate_closure) to connect with David Barina's verified 2⁷¹ computational frontier.

Local Build & Verification

bash
lake build
lake env lean BealeCollatz/PuristAudit.lean
lake exe lean4checker BealeCollatzLemmas
lake exe lean4checker BealeCollatz
lake exe lean4checker BealeFramework_v4_1_3
Use code with caution.
