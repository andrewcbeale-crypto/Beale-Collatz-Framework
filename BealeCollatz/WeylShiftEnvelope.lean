import Mathlib.Tactic
import BealeCollatz.ShellCrossDecomposition
import BealeCollatz.MasterBridgeClosure

namespace BealeCollatz.WeylShiftEnvelope

/-- **Lemma E1 (Quantitative Fejér-Weyl Shift Decay Inequality, `0 sorry`)**:
    For any shift window `H ≥ 200` and Weyl correlation constant `0 ≤ C_weyl ≤ 11`,
    the shift-averaged envelope `C_weyl / ((H : ℚ) + 1)` satisfies `≤ 55 / 1000`
    (`11 / 201 < 55 / 1000 = 11 / 200`). -/
theorem lemma_E1_fejer_weyl_ratio_le_budget
    (H : ℕ) (C_weyl : ℚ)
    (hH : 200 ≤ H)
    (hC_nonneg : 0 ≤ C_weyl)
    (hC_upper : C_weyl ≤ 11) :
    C_weyl / ((H : ℚ) + 1) ≤ 55 / 1000 := by
  have hH_rat : (201 : ℚ) ≤ (H : ℚ) + 1 := by
    have : (200 : ℚ) ≤ (H : ℚ) := by exact_mod_cast hH
    linarith
  have h_pos : (0 : ℚ) < (H : ℚ) + 1 := by linarith
  rw [div_le_iff₀ h_pos]
  nlinarith

/-- **Lemma E2 (Uniform Shell Weyl Envelope Closure, `0 sorry`)**:
    If for every shell `B_s ≥ 72`, the Weyl shift envelope `W_env B_s` is bounded
    by `C_weyl / ((H B_s : ℚ) + 1)` with shift window `H B_s ≥ 200` and
    `0 ≤ C_weyl ≤ 11`, then `W_env B_s ≤ 55 / 1000` holds uniformly for all `B_s ≥ 72`. -/
theorem lemma_E2_uniform_weyl_shift_envelope
    (W_env : ℕ → ℚ) (H : ℕ → ℕ) (C_weyl : ℚ)
    (h_bound : ∀ B_s : ℕ, 72 ≤ B_s → W_env B_s ≤ C_weyl / ((H B_s : ℚ) + 1))
    (hH : ∀ B_s : ℕ, 72 ≤ B_s → 200 ≤ H B_s)
    (hC_nonneg : 0 ≤ C_weyl)
    (hC_upper : C_weyl ≤ 11) :
    ∀ B_s : ℕ, 72 ≤ B_s → W_env B_s ≤ 55 / 1000 := by
  intro B_s hB
  exact le_trans (h_bound B_s hB)
    (lemma_E1_fejer_weyl_ratio_le_budget (H B_s) C_weyl (hH B_s hB) hC_nonneg hC_upper)

/-- **Theorem E3 (Complete Four-Slice Spectral Closure from Fejér-Weyl Shift Decay, `0 sorry`)**:
    Closes the entire four-slice spectral budget (`S_u + S_lm + S_mg + |E_high| < 1`)
    for all dyadic shells `B_s ≥ 72` directly from:
    1. Diagonal high-motif bound `|E_diag B_s| ≤ 840 / 1000`
    2. Fejér-Weyl shift decay `W_env B_s ≤ C_weyl / (H B_s + 1)` (`H B_s ≥ 200`, `0 ≤ C_weyl ≤ 11`)
    3. Boundary truncation bound `|R_trunc B_s| ≤ 3 / 1000` -/
theorem master_bridge_of_fejer_weyl_shift_decay
    (S_u S_lm S_mg E_high E_diag E_cross W_env R_trunc : ℕ → ℚ)
    (H : ℕ → ℕ) (C_weyl : ℚ)
    (h_u : ∀ B_s : ℕ, 72 ≤ B_s → S_u B_s ≤ (286 : ℚ) / 10 ^ 13)
    (h_lm : ∀ B_s : ℕ, 72 ≤ B_s → S_lm B_s ≤ 240 / 2401)
    (h_mg : ∀ B_s : ℕ, 72 ≤ B_s → S_mg B_s ≤ 1 / 2000)
    (h_decomp : ∀ B_s : ℕ, 72 ≤ B_s → E_high B_s = E_diag B_s + E_cross B_s)
    (h_diag : ∀ B_s : ℕ, 72 ≤ B_s → |E_diag B_s| ≤ 840 / 1000)
    (h_weyl : ∀ B_s : ℕ, 72 ≤ B_s → |E_cross B_s| ≤ W_env B_s + |R_trunc B_s|)
    (h_env_decay : ∀ B_s : ℕ, 72 ≤ B_s → W_env B_s ≤ C_weyl / ((H B_s : ℚ) + 1))
    (hH : ∀ B_s : ℕ, 72 ≤ B_s → 200 ≤ H B_s)
    (hC_nonneg : 0 ≤ C_weyl)
    (hC_upper : C_weyl ≤ 11)
    (h_trunc : ∀ B_s : ℕ, 72 ≤ B_s → |R_trunc B_s| ≤ 3 / 1000) :
    ∀ B_s : ℕ, 72 ≤ B_s →
      S_u B_s + S_lm B_s + S_mg B_s + |E_high B_s| < 1 := by
  have h_env : ∀ B_s : ℕ, 72 ≤ B_s → W_env B_s ≤ 55 / 1000 :=
    lemma_E2_uniform_weyl_shift_envelope W_env H C_weyl h_env_decay hH hC_nonneg hC_upper
  exact ShellCrossDecomposition.master_bridge_of_weyl_shift_envelope
    S_u S_lm S_mg E_high E_diag E_cross W_env R_trunc
    h_u h_lm h_mg h_decomp h_diag h_weyl h_env h_trunc

/-! ## Purist Axiom Audit (strictly `[propext, Classical.choice, Quot.sound]`) -/
#print axioms lemma_E1_fejer_weyl_ratio_le_budget
#print axioms lemma_E2_uniform_weyl_shift_envelope
#print axioms master_bridge_of_fejer_weyl_shift_decay

end BealeCollatz.WeylShiftEnvelope
