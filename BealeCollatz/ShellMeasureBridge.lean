import Mathlib.Data.Finset.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BealeCollatz.ShellMeasureBridge

/-- Concrete dyadic shell `J_{B_s} = [2^(B_s - 1), 2^B_s)` of `B_s`-bit integers. -/
def dyadicShell (B_s : ℕ) : Finset ℕ :=
  Finset.Ico (2 ^ (B_s - 1)) (2 ^ B_s)

/-- Concrete integer count of non-descending survivors in `J_{B_s}`
    satisfying a given trajectory survival predicate `survives`. -/
def rawSurvivorCount (B_s : ℕ) (survives : ℕ → Prop) [DecidablePred survives] : ℕ :=
  ((dyadicShell B_s).filter survives).card

/-- Interface capturing the exact Fejér spectral decomposition of an indicator sum:
    - `mainTerm B_s`: zero-frequency smooth measure (`μ_majorant`).
    - `errorTerm B_s`: signed sum of non-zero Fourier modes (`E_total`).
    - `fejerMajorantBound`: point-wise indicator majorization `1_{survives}(x) ≤ F_H(x) / H`. -/
structure FejerSpectralDecomposition (B_s : ℕ) (survives : ℕ → Prop) [DecidablePred survives] where
  mainTerm : ℚ
  errorTerm : ℚ
  h_nonneg_main : 0 ≤ mainTerm
  h_majorant : ((rawSurvivorCount B_s survives : ℕ) : ℚ) ≤ mainTerm + errorTerm

/-- **Bridge Lemma 1 (Signed Error to Absolute Error Bound)**:
    Converts the exact Fejér spectral decomposition `N_surv ≤ μ_majorant + E_total`
    into the absolute discrepancy form `N_surv ≤ μ_majorant + |E_total|` used by
    `SealedRationalBounds` in `BealeFramework_v4_1_3.lean`. -/
theorem rawSurvivorCount_le_abs_budget
    (B_s : ℕ) (survives : ℕ → Prop) [DecidablePred survives]
    (F : FejerSpectralDecomposition B_s survives) :
    ((rawSurvivorCount B_s survives : ℕ) : ℚ) ≤ F.mainTerm + |F.errorTerm| := by
  have h1 : ((rawSurvivorCount B_s survives : ℕ) : ℚ) ≤ F.mainTerm + F.errorTerm :=
    F.h_majorant
  have h2 : F.errorTerm ≤ |F.errorTerm| := le_abs_self F.errorTerm
  linarith

/-- **Bridge Lemma 2 (Discrete Integer Threshold Closure)**:
    Because `rawSurvivorCount` is a natural number (`ℕ`), proving that the rational
    spectral budget `mainTerm + |errorTerm|` is strictly less than `1` forces
    `rawSurvivorCount = 0` identically. -/
theorem rawSurvivorCount_eq_zero_of_budget_lt_one
    (B_s : ℕ) (survives : ℕ → Prop) [DecidablePred survives]
    (F : FejerSpectralDecomposition B_s survives)
    (h_budget : F.mainTerm + |F.errorTerm| < 1) :
    rawSurvivorCount B_s survives = 0 := by
  have h_le : ((rawSurvivorCount B_s survives : ℕ) : ℚ) ≤ F.mainTerm + |F.errorTerm| :=
    rawSurvivorCount_le_abs_budget B_s survives F
  have h_lt : ((rawSurvivorCount B_s survives : ℕ) : ℚ) < 1 := by linarith
  exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast h_lt)

/-- **Bridge Lemma 3 (Four-Slice Error Budget Glue)**:
    Directly links `rawSurvivorCount` to the four-slice rational split in
    `BealeFramework_v4_1_3.lean` (`286/10^13 + 240/2401 + 1/2000 + |E_high| < 1`). -/
theorem rawSurvivorCount_eq_zero_of_four_slice_bounds
    (B_s : ℕ) (survives : ℕ → Prop) [DecidablePred survives]
    (F : FejerSpectralDecomposition B_s survives)
    (E_high : ℚ)
    (h_mu : F.mainTerm ≤ 286 / 10 ^ 13)
    (h_err_split : |F.errorTerm| ≤ (240 : ℚ) / 2401 + 1 / 2000 + |E_high|)
    (h_high : |E_high| < 899 / 1000) :
    rawSurvivorCount B_s survives = 0 := by
  apply rawSurvivorCount_eq_zero_of_budget_lt_one B_s survives F
  have h_num : (286 : ℚ) / 10 ^ 13 + 240 / 2401 + 1 / 2000 + 899 / 1000 < 1 := by
    norm_num
  linarith

/-- **Bridge Lemma 4 (Indicator Majorization Sum Inequality)**:
    Proves the foundational sum bound: if every surviving integer `x ∈ J_{B_s}`
    has a weight `w x ≥ 1` and every non-surviving integer has `w x ≥ 0`, then
    `rawSurvivorCount B_s survives ≤ ∑ x ∈ dyadicShell B_s, w x`. -/
theorem rawSurvivorCount_le_weight_sum
    (B_s : ℕ) (survives : ℕ → Prop) [DecidablePred survives]
    (w : ℕ → ℚ)
    (h_nonneg : ∀ x ∈ dyadicShell B_s, 0 ≤ w x)
    (h_one_on_surv : ∀ x ∈ dyadicShell B_s, survives x → 1 ≤ w x) :
    ((rawSurvivorCount B_s survives : ℕ) : ℚ) ≤ ∑ x ∈ dyadicShell B_s, w x := by
  unfold rawSurvivorCount
  have h_card : (((dyadicShell B_s).filter survives).card : ℚ) =
      ∑ x ∈ (dyadicShell B_s).filter survives, (1 : ℚ) := by
    simp
  rw [h_card]
  calc
    ∑ x ∈ (dyadicShell B_s).filter survives, (1 : ℚ)
        ≤ ∑ x ∈ (dyadicShell B_s).filter survives, w x := by
          apply Finset.sum_le_sum
          intro x hx
          rw [Finset.mem_filter] at hx
          exact h_one_on_surv x hx.1 hx.2
    _ ≤ ∑ x ∈ dyadicShell B_s, w x := by
                 refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (Finset.filter_subset _ _)
          intro x hx _
          exact h_nonneg x hx

-- Purist Axiom Checks
#print axioms rawSurvivorCount_le_abs_budget
#print axioms rawSurvivorCount_eq_zero_of_budget_lt_one
#print axioms rawSurvivorCount_eq_zero_of_four_slice_bounds
#print axioms rawSurvivorCount_le_weight_sum

end BealeCollatz.ShellMeasureBridge
