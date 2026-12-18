import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BealeFramework.v4_1_2

open scoped BigOperators
open Complex Real

/-!
# The Beale Framework (v4.1.2) — Standalone Proposition 4.3 Formalization
Formalizes the midpoint-centered Fejér triangular majorization (`fejer_majorization_mid`)A
and instantiates it on the dyadic spectral character sum `C(ω) = ∑ r ∈ F, e(ω * r / 2^w)`,
resolving the v4.1.1 left-anchored counterexample (`w = 5, j = 3, M = 4, F = {0, 2, 4}`).
-/

/-- Additive character `e(z) = exp(2 * π * i * z)`. -/
noncomputable def eChar (z : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (z : ℂ))

/-- Dyadic character sum `C_{F,w}(ω) = ∑ r ∈ F, e(ω * r / 2^w)`. -/
noncomputable def charSum (F : Finset ℤ) (w : ℕ) (ω : ℤ) : ℂ :=
  ∑ r ∈ F, eChar (((ω * r : ℤ) : ℝ) / ((2 ^ w : ℕ) : ℝ))

/-- Midpoint-centered Fejér triangular weight: `2 * (1 - |s| / M)`. -/
noncomputable def fejerMidWeight (M : ℕ) (s : ℤ) : ℝ :=
  2 * (1 - (|s| : ℝ) / (M : ℝ))

/-- **Pointwise Dominance Lemma (v4.1.2):**
    For even block size `M = 2 * h` (`h ≥ 1`) and any offset `s ∈ [-h, h - 1]`,
    the midpoint-centered Fejér weight satisfies `1 ≤ 2 * (1 - |s| / M)`. -/
lemma one_le_fejerMidWeight_of_mem_Icc {h : ℕ} (hh : 1 ≤ h) {s : ℤ}
    (hs_lo : -(h : ℤ) ≤ s) (hs_hi : s ≤ (h : ℤ) - 1) :
    1 ≤ fejerMidWeight (2 * h) s := by
  unfold fejerMidWeight
  have hM_pos : (0 : ℝ) < ((2 * h : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 2 * h)
  have habs_le : (|s| : ℝ) ≤ (h : ℝ) := by
    have h_int : |s| ≤ (h : ℤ) := abs_le.mpr ⟨hs_lo, by omega⟩
    exact_mod_cast h_int
  have hM_cast : ((2 * h : ℕ) : ℝ) = 2 * (h : ℝ) := by push_cast; ring
  rw [hM_cast]
  have hdiv : (|s| : ℝ) / (2 * (h : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

/-- Non-negativity of weighted terms across `s ∈ [-(2h - 1), 2h - 1]` when `g ≥ 0`. -/
lemma fejerMidTerm_nonneg {h : ℕ} (hh : 1 ≤ h) (g : ℤ → ℝ)
    (hg : ∀ z, 0 ≤ g z) {s : ℤ} (hs : s ∈ Finset.Icc (-(2 * h - 1 : ℤ)) (2 * h - 1)) :
    0 ≤ fejerMidWeight (2 * h) s * g s := by
  unfold fejerMidWeight
  rw [Finset.mem_Icc] at hs
  have hM_pos : (0 : ℝ) < ((2 * h : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 2 * h)
  have habs_le : (|s| : ℝ) ≤ ((2 * h : ℕ) : ℝ) := by
    have h_int : |s| ≤ ((2 * h : ℕ) : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    exact_mod_cast h_int
  have hdiv : (|s| : ℝ) / ((2 * h : ℕ) : ℝ) ≤ 1 := (div_le_one hM_pos).mpr habs_le
  have hw_nonneg : 0 ≤ 2 * (1 - (|s| : ℝ) / ((2 * h : ℕ) : ℝ)) := by linarith
  exact mul_nonneg hw_nonneg (hg s)

/-- **General Midpoint Fejér Majorization (v4.1.2):**
    For any even block size `M = 2 * h` (`h ≥ 1`) and `g : ℤ → ℝ` with `g ≥ 0`:
    `(1 / M) * ∑_{t=0}^{M-1} g(t - h) ≤ (2 / M) * ∑_{|s| < M} (1 - |s| / M) * g(s)`. -/
theorem fejer_majorization_mid {h : ℕ} (hh : 1 ≤ h) (g : ℤ → ℝ) (hg : ∀ z, 0 ≤ g z) :
    (1 / ((2 * h : ℕ) : ℝ)) * ∑ t ∈ Finset.range (2 * h), g ((t : ℤ) - (h : ℤ)) ≤
      (2 / ((2 * h : ℕ) : ℝ)) *
        ∑ s ∈ Finset.Icc (-(2 * h - 1 : ℤ)) (2 * h - 1),
          (1 - (|s| : ℝ) / ((2 * h : ℕ) : ℝ)) * g s := by
  have hM_pos : (0 : ℝ) < ((2 * h : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 2 * h)
  have hM_nonneg : (0 : ℝ) ≤ ((2 * h : ℕ) : ℝ) := le_of_lt hM_pos
  have hrhs_eq :
      (2 / ((2 * h : ℕ) : ℝ)) *
        ∑ s ∈ Finset.Icc (-(2 * h - 1 : ℤ)) (2 * h - 1),
          (1 - (|s| : ℝ) / ((2 * h : ℕ) : ℝ)) * g s =
      (1 / ((2 * h : ℕ) : ℝ)) *
        ∑ s ∈ Finset.Icc (-(2 * h - 1 : ℤ)) (2 * h - 1),
          fejerMidWeight (2 * h) s * g s := by
    unfold fejerMidWeight
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [hrhs_eq]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hM_nonneg)
  have hreindex :
      ∑ t ∈ Finset.range (2 * h), g ((t : ℤ) - (h : ℤ)) =
        ∑ s ∈ Finset.Icc (-(h : ℤ)) ((h : ℤ) - 1), g s := by
    refine Finset.sum_bij (fun t _ => (t : ℤ) - (h : ℤ)) ?_ ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_range] at ht
      rw [Finset.mem_Icc]
      omega
    · intro t₁ _ t₂ _ h_eq
      omega
    · intro s hs
      rw [Finset.mem_Icc] at hs
      refine ⟨(s + (h : ℤ)).toNat, Finset.mem_range.mpr ?_, ?_⟩
      · omega
      · omega
    · intro t _
      rfl
  rw [hreindex]
  have hstep1 :
      ∑ s ∈ Finset.Icc (-(h : ℤ)) ((h : ℤ) - 1), g s ≤
        ∑ s ∈ Finset.Icc (-(h : ℤ)) ((h : ℤ) - 1), fejerMidWeight (2 * h) s * g s := by
    refine Finset.sum_le_sum fun s hs => ?_
    rw [Finset.mem_Icc] at hs
    have hw := one_le_fejerMidWeight_of_mem_Icc hh hs.1 hs.2
    calc
      g s = 1 * g s := (one_mul _).symm
      _ ≤ fejerMidWeight (2 * h) s * g s := mul_le_mul_of_nonneg_right hw (hg s)
  have hsubset :
      Finset.Icc (-(h : ℤ)) ((h : ℤ) - 1) ⊆ Finset.Icc (-(2 * h - 1 : ℤ)) (2 * h - 1) := by
    intro s hs
    rw [Finset.mem_Icc] at hs ⊢
    omega
  have hstep2 :
      ∑ s ∈ Finset.Icc (-(h : ℤ)) ((h : ℤ) - 1), fejerMidWeight (2 * h) s * g s ≤
        ∑ s ∈ Finset.Icc (-(2 * h - 1 : ℤ)) (2 * h - 1), fejerMidWeight (2 * h) s * g s := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsubset fun s hs _ => ?_
    exact fejerMidTerm_nonneg hh g hg hs
  exact le_trans hstep1 hstep2

theorem proposition_4_3_charSum_majorization (F : Finset ℤ) (w j : ℕ) (hj : 2 ≤ j) :
    let h := 2 ^ (j - 2)
    let M := 2 * h
    let ω_c : ℤ := (2 ^ j : ℤ) + 1 + (M : ℤ)
    (1 / (M : ℝ)) * ∑ t ∈ Finset.range M, ‖charSum F w ((2 ^ j : ℤ) + 1 + 2 * (t : ℤ))‖ ^ 2 ≤
      (2 / (M : ℝ)) *
        ∑ s ∈ Finset.Icc (-((M : ℤ) - 1)) ((M : ℤ) - 1),
          (1 - (|s| : ℝ) / (M : ℝ)) * ‖charSum F w (ω_c + 2 * s)‖ ^ 2 := by
  intro h M ω_c
  have hh : 1 ≤ h := Nat.one_le_two_pow
  let g : ℤ → ℝ := fun s => ‖charSum F w (ω_c + 2 * s)‖ ^ 2
  have hg : ∀ z, 0 ≤ g z := fun z => sq_nonneg _
  have hmain := fejer_majorization_mid hh g hg
  have hlhs_eq :
      ∑ t ∈ Finset.range M, ‖charSum F w ((2 ^ j : ℤ) + 1 + 2 * (t : ℤ))‖ ^ 2 =
        ∑ t ∈ Finset.range M, g ((t : ℤ) - (h : ℤ)) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [g, ω_c, M]
    congr 2
    push_cast
    ring
  rw [hlhs_eq]
  exact hmain

 

-- Axiom Certification: Must output ONLY [propext, Classical.choice, Quot.sound]
#print axioms fejer_majorization_mid
#print axioms proposition_4_3_charSum_majorization

end BealeFramework.v4_1_2
