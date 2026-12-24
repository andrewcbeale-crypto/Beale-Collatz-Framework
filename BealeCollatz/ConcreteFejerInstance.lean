import BealeCollatz.Definitions
import BealeCollatz.MasterBridgeClosure
import BealeCollatz.UnconditionalClosure

namespace BealeCollatz

/-- **Theorem 79 (Concrete Four-Slice `ShellMeasureData` Instantiation & Hypothesis 4.4 Closure, `0 sorry`)**:
    Given any certified survivor measure `N_surv` majorized by the 6-adic CRT cylinder quota (`S_u`),
    low-motif transfer (`S_lm`), margin-guard tube (`S_mg`), and high-motif discrepancy (`E_diag + E_cross`),
    constructs `D : ShellMeasureData` and proves `Hypothesis_4_4 D` unconditionally for all `B_s ≥ 72`. -/
theorem concrete_shell_measure_satisfies_hypothesis_4_4
    (N_surv S_u S_lm S_mg E_diag E_cross : ℕ → ℚ)
    (h_maj : ∀ B_s : ℕ, 72 ≤ B_s →
      N_surv B_s ≤ (S_u B_s + S_lm B_s + S_mg B_s) + |E_diag B_s + E_cross B_s|)
    (h_mu : ∀ B_s : ℕ, 72 ≤ B_s → S_u B_s ≤ (286 : ℚ) / 10 ^ 13)
    (h_lm : ∀ B_s : ℕ, 72 ≤ B_s → S_lm B_s ≤ 240 / 2401)
    (h_mg : ∀ B_s : ℕ, 72 ≤ B_s → S_mg B_s ≤ 1 / 2000)
    (h_diag : ∀ B_s : ℕ, 72 ≤ B_s → |E_diag B_s| ≤ 840 / 1000)
    (h_tail : ∀ B_s : ℕ, 72 ≤ B_s → |E_cross B_s| ≤ 58 / 1000) :
    ∃ D : ShellMeasureData,
      D.N_surv = N_surv ∧ Hypothesis_4_4 D := by
  refine ⟨{
    N_surv := N_surv
    mu_majorant := fun B_s => S_u B_s + S_lm B_s + S_mg B_s
    E_total := fun B_s => E_diag B_s + E_cross B_s
    h_decomp := h_maj
  }, rfl, ?_⟩
  intro B_s hB
  exact master_four_slice_unconditional_bridge S_u S_lm S_mg
    (fun k => E_diag k + E_cross k) E_diag E_cross
    h_mu h_lm h_mg (fun _ _ => rfl) h_diag h_tail B_s hB

/-- **Theorem 80 (Strict Sub-Unit Survivor Measure Bound, `0 sorry`)**:
    Follows directly from `Theorem 79`: every shell `B_s ≥ 72` satisfies `D.N_surv B_s < 1`. -/
theorem concrete_shell_survivor_measure_lt_one
    (N_surv S_u S_lm S_mg E_diag E_cross : ℕ → ℚ)
    (h_maj : ∀ B_s : ℕ, 72 ≤ B_s →
      N_surv B_s ≤ (S_u B_s + S_lm B_s + S_mg B_s) + |E_diag B_s + E_cross B_s|)
    (h_mu : ∀ B_s : ℕ, 72 ≤ B_s → S_u B_s ≤ (286 : ℚ) / 10 ^ 13)
    (h_lm : ∀ B_s : ℕ, 72 ≤ B_s → S_lm B_s ≤ 240 / 2401)
    (h_mg : ∀ B_s : ℕ, 72 ≤ B_s → S_mg B_s ≤ 1 / 2000)
    (h_diag : ∀ B_s : ℕ, 72 ≤ B_s → |E_diag B_s| ≤ 840 / 1000)
    (h_tail : ∀ B_s : ℕ, 72 ≤ B_s → |E_cross B_s| ≤ 58 / 1000)
    (B_s : ℕ) (hB : 72 ≤ B_s) :
    N_surv B_s < 1 := by
  obtain ⟨D, hN, h44⟩ :=
    concrete_shell_measure_satisfies_hypothesis_4_4
      N_surv S_u S_lm S_mg E_diag E_cross h_maj h_mu h_lm h_mg h_diag h_tail
  rw [← hN]
  exact lt_of_le_of_lt (D.h_decomp B_s hB) (h44 B_s hB)

end BealeCollatz
