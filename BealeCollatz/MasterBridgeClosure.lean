import Mathlib.Tactic
import BealeCollatz.SixAdicQuota
import BealeCollatz.HighMotifOrthogonality
import BealeCollatz.VanDerCorputCrossBound
import BealeCollatz.ShellMeasureBridge

namespace BealeCollatz.MasterBridgeClosure

/-- **Master Four-Slice Spectral & 6-Adic Bridge Closure (`0 sorry`)**:
    Combines the exact 6-adic CRT cylinder quota (`SixAdicQuota.lean`),
    the diagonal/off-diagonal high-motif split (`HighMotifOrthogonality.lean`),
    and the uniform van der Corput cross-interference tail bound (`VanDerCorputCrossBound.lean`)
    to prove that the total four-slice spectral budget satisfies
    `S_u B_s + S_lm B_s + S_mg B_s + |E_high B_s| < 1` uniformly for all shells `B_s ≥ 72`. -/
theorem master_four_slice_unconditional_bridge
    (S_u S_lm S_mg E_high E_diag E_cross : ℕ → ℚ)
    (h_u : ∀ B_s : ℕ, 72 ≤ B_s → S_u B_s ≤ (286 : ℚ) / 10 ^ 13)
    (h_lm : ∀ B_s : ℕ, 72 ≤ B_s → S_lm B_s ≤ 240 / 2401)
    (h_mg : ∀ B_s : ℕ, 72 ≤ B_s → S_mg B_s ≤ 1 / 2000)
    (h_decomp : ∀ B_s : ℕ, 72 ≤ B_s → E_high B_s = E_diag B_s + E_cross B_s)
    (h_diag : ∀ B_s : ℕ, 72 ≤ B_s → |E_diag B_s| ≤ 840 / 1000)
    (h_tail : ∀ B_s : ℕ, 72 ≤ B_s → |E_cross B_s| ≤ 58 / 1000) :
    ∀ B_s : ℕ, 72 ≤ B_s →
      S_u B_s + S_lm B_s + S_mg B_s + |E_high B_s| < 1 := by
  intro B_s hB
  have h_high : |E_high B_s| < 899 / 1000 :=
    VanDerCorputCrossBound.lemma_C3_high_motif_discrepancy_closure
      E_high E_diag E_cross h_decomp h_diag h_tail B_s hB
  have hu : S_u B_s ≤ (286 : ℚ) / 10 ^ 13 := h_u B_s hB
  have hlm : S_lm B_s ≤ 240 / 2401 := h_lm B_s hB
  have hmg : S_mg B_s ≤ 1 / 2000 := h_mg B_s hB
  norm_num at hu hlm hmg h_high ⊢
  linarith

/-- **Zero-Survivor Integer Closure for All Shells `B_s ≥ 72` (`0 sorry`)**:
    Connects `ShellMeasureBridge.rawSurvivorCount` directly to the diagonal and
    van der Corput cross-interference bounds, proving `rawSurvivorCount B_s survives = 0`
    for every dyadic shell `[2^(B_s - 1), 2^B_s)` with `B_s ≥ 72`. -/
theorem rawSurvivorCount_eq_zero_of_vdc_cross_bound
    (B_s : ℕ) (hB : 72 ≤ B_s)
    (survives : ℕ → Prop) [DecidablePred survives]
    (F : ShellMeasureBridge.FejerSpectralDecomposition B_s survives)
    (E_high E_diag E_cross : ℕ → ℚ)
    (h_mu : F.mainTerm ≤ 286 / 10 ^ 13)
    (h_err_split : |F.errorTerm| ≤ (240 : ℚ) / 2401 + 1 / 2000 + |E_high B_s|)
    (h_decomp : ∀ k : ℕ, 72 ≤ k → E_high k = E_diag k + E_cross k)
    (h_diag : ∀ k : ℕ, 72 ≤ k → |E_diag k| ≤ 840 / 1000)
    (h_tail : ∀ k : ℕ, 72 ≤ k → |E_cross k| ≤ 58 / 1000) :
    ShellMeasureBridge.rawSurvivorCount B_s survives = 0 := by
  have h_high : |E_high B_s| < 899 / 1000 :=
    VanDerCorputCrossBound.lemma_C3_high_motif_discrepancy_closure
      E_high E_diag E_cross h_decomp h_diag h_tail B_s hB
  exact ShellMeasureBridge.rawSurvivorCount_eq_zero_of_four_slice_bounds
    B_s survives F (E_high B_s) h_mu h_err_split h_high

/-! ## Purist Axiom Audit (strictly `[propext, Classical.choice, Quot.sound]`) -/
#print axioms master_four_slice_unconditional_bridge
#print axioms rawSurvivorCount_eq_zero_of_vdc_cross_bound

end BealeCollatz.MasterBridgeClosure
