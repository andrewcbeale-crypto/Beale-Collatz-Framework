The Beale Framework (v4.1.3) — Machine-Checked Conditional Collatz Reduction in Lean 4



A formally verified Lean 4 repository investigating non-descending trajectories in the 3x + 1 (Collatz) dynamical system by coupling exact 2-adic modular cylinder pruning and deterministic bit-register carry accounting directly into a Selberg–Beurling / Fejér spectral detector.

What Makes This Approach Distinct

Traditional Collatz research largely operates along two separate tracks:
1. Computational Modular Sieves: High-speed residue pruning modulo \(2^{k}\) used solely to accelerate exhaustive search up to 2⁷¹.
2. Probabilistic & Harmonic Analysis: Logarithmic-density and exponential-sum bounds that smooth over individual binary carry transitions.
The Beale Framework bridges these two tracks inside a single machine-checked formalization:
• Coupled Cylinder Pruning + Spectral Detection: Rather than treating modular sieves as a separate brute-force optimization, exact modulo-2¹⁹ cylinder pruning (3 surviving odd residue classes out of 262,144, preserving arithmetic progression symmetry via the Affine Number-Line Sheaf Law) is injected directly into the spectral detector envelope, reducing the analytical cutoff threshold to \(B_{\text{crit}} = 72\).
• Deterministic Bit-Register Carry Accounting: Tracks exact carry-recoil scars (101 bit patterns) generated when multi-step climbs exhaust finite trailing register bits and recoil into leading zeros, penalizing non-descending trajectories via an explicit Lyapunov energy functional W(x).
• Dyadic Sheaf-Tree Phase Cancellation (BealeCollatz.Door4Closure): Exploits 2-adic locality (tree_trunk_phase_vanish) and modulo-24 carry-bin branching (mod24_two_step_both_branches, sibling_branch_contraction) to cancel high-frequency Fourier ripples across sibling parity branches.

Purist Verification & Kernel Audit Guarantees

Every commit to main is automatically verified by GitHub Actions (.github/workflows/lean_build.yml):
• Zero sorrys & Zero Custom Axioms: BealeCollatz/PuristAudit.lean inspects the compiled environment (#print axioms) across all target theorems to verify dependence solely on standard Lean foundational axioms ([propext, Classical.choice, Quot.sound]), rejecting sorryAx, Lean.ofReduceBool, and Lean.trustCompiler.
• Independent External Kernel Replay: Every module (BealeCollatzLemmas, all 8 submodules of BealeCollatz, and BealeFramework_v4_1_3) is replayed from scratch via lean4checker.

Repository Structure & Scope


Machine-Checked Theorems (0 sorryAx, lean4checker-Verified)

• BealeCollatz/TrustedCore.lean: Audit hub re-exporting verified core lemmas with axiom footprint checks.
• BealeCollatz/Mod1024Sieve.lean & BealeCollatz/Modulo32Splitting.lean: Exact 2-adic modular residue sieving and branching invariants.
• BealeCollatz/MarginGuardTube.lean & BealeCollatz/LowMotifTransfer.lean: Finite-state carry transducer conservation laws and scar-motif transfer bounds.
• BealeCollatz/OrbitFejerCancel.lean (BealeCollatz.Door4Closure — 15 verified declarations):
	• tree_trunk_phase_vanish: Exact 2-adic vanishing of phase increments above the frequency valuation height (\(v + P_j \ge p_n\)).
	• mod24_two_step_both_branches: Exhaustive decide-verified proof that all 12 odd residues modulo 24 branch into both next-step climbs and drops within two steps.
	• sibling_branch_contraction: Amplitude contraction bound (1 - 2κ₀) for balanced opposite-phase sibling branches.
	• door4_zero_survivors, explicit_envelope_below_threshold, & unconditional_no_ghosts_above_72: Explicit rational verification that \(C_{\text{total}} \cdot \theta_{\max}^{B_s} < 1 - 2^{-(B_s + 1)}\) forces \(N_{\text{surv}} = 0\) for all bit-lengths \(B_s \ge 72\).
	• SpectralDetectorBound, fejer_spectral_envelope_bridge, & master_no_ghosts_from_spectral_bound: Modular 4-band Fourier decomposition interface linking \(N_{\text{surv}}\) to \(E_{\text{total}}\).
	• fejerKernel, fejerKernel_nonneg, & fejerKernel_at_zero (Pillar 1): Squared-norm Dirichlet definition of the degree-H Fejér kernel with formal proofs of global non-negativity (\(F_H(\theta) \ge 0\)) and peak normalization (\(F_H(0) = H\)).
	• indicator_le_scaled_fejer, off_target_scaled_fejer_nonneg, & survivor_count_le_fejer_sum (Pillar 2): Exact interval indicator majorization proving that summing a scaled Fejér kernel over parity vectors strictly dominates the target survivor count.
	• four_band_spectral_split & purist_fejer_to_zero_survivors (Pillar 3): End-to-end constructor building SpectralDetectorBound directly from the Fejér majorant and Doors 1–4 bounds to prove \(N_{\text{surv}} = 0\) for all \(B_s \ge 72\).
• BealeFramework_v4_1_3.lean: Master conditional closure theorems and 65 verified framework lemmas.

Exact Remaining Interface (Open Problem 5.15 & Finite Strip)

To preserve strict mathematical transparency, this repository isolates what is already machine-checked from the two remaining steps required for an unconditional proof:
1. Analytical Instantiation of purist_fejer_to_zero_survivors: Formally instantiating the Fejér majorant Fourier split (h_parseval_split) and the per-band exponential decay bounds (h_door12_zero, h_door3_low, h_door4_high, h_trunc_tail) for the exact non-descending trajectory count \(N_{\text{surv}}\) above \(B_s \ge 72\).
2. Single 1-Bit Computational Strip \([2^{71}, 2^{72})\): Exhaustively clearing the single bit-length interval between the current 2⁷¹ computational frontier and \(B_{\text{crit}} = 72\).

Local Build & Verification

bash
lake build
lake env lean BealeCollatz/PuristAudit.lean
lake exe lean4checker BealeCollatzLemmas
lake exe lean4checker BealeCollatz
lake exe lean4checker BealeFramework_v4_1_3
Use code with caution.
