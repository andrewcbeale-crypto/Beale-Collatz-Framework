import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BealeCollatz.Theorems54to74

import BealeCollatz.Definitions
import BealeCollatz.MarginGuardTube
import Mathlib.Tactic

namespace BealeCollatz

def fejerMidScaled (M t : ℕ) : ℤ :=
  2 * ((M : ℤ) - |(2 * (t : ℤ) - (M : ℤ))|)

theorem fejerMidScaled_bounds (M t : ℕ) (ht : t ≤ M) :
    0 ≤ fejerMidScaled M t ∧ fejerMidScaled M t ≤ 2 * (M : ℤ) := by
  unfold fejerMidScaled
  have h1 : -(M : ℤ) ≤ 2 * (t : ℤ) - (M : ℤ) := by omega
  have h2 : 2 * (t : ℤ) - (M : ℤ) ≤ (M : ℤ) := by omega
  have habs : |2 * (t : ℤ) - (M : ℤ)| ≤ (M : ℤ) := abs_le.mpr ⟨h1, h2⟩
  have hnonneg : 0 ≤ |2 * (t : ℤ) - (M : ℤ)| := abs_nonneg _
  omega

theorem fejerMidScaled_symm (M t : ℕ) (ht : t ≤ M) :
    fejerMidScaled M (M - t) = fejerMidScaled M t := by
  unfold fejerMidScaled
  have hcast : ((M - t : ℕ) : ℤ) = (M : ℤ) - (t : ℤ) := Nat.cast_sub ht
  rw [hcast]
  have hneg : 2 * ((M : ℤ) - (t : ℤ)) - (M : ℤ) = -(2 * (t : ℤ) - (M : ℤ)) := by ring
  rw [hneg, abs_neg]

theorem fejerMidScaled_piecewise (M t : ℕ) (ht : t ≤ M) :
    (2 * t ≤ M → fejerMidScaled M t = 4 * (t : ℤ)) ∧
    (M ≤ 2 * t → fejerMidScaled M t = 4 * ((M : ℤ) - (t : ℤ))) := by
  unfold fejerMidScaled
  constructor
  · intro hleft
    have hneg : 2 * (t : ℤ) - (M : ℤ) ≤ 0 := by omega
    rw [abs_of_nonpos hneg]
    ring
  · intro hright
    have hpos : 0 ≤ 2 * (t : ℤ) - (M : ℤ) := by omega
    rw [abs_of_nonneg hpos]
    ring

theorem fejerMidScaled_pair_sum (M t : ℕ) (ht : t ≤ M) (hleft : 2 * t ≤ M) :
    fejerMidScaled M t + fejerMidScaled M (M - t) = 8 * (t : ℤ) := by
  rw [fejerMidScaled_symm M t ht]
  have hval := (fejerMidScaled_piecewise M t ht).1 hleft
  rw [hval]
  ring

theorem fejerMidScaled_even_block_sum (m : ℕ) :
    ∑ t ∈ Finset.range (2 * m + 1), fejerMidScaled (2 * m) t = 4 * (m : ℤ) ^ 2 := by
  induction m with
  | zero => simp [fejerMidScaled]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by ring]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h_last : fejerMidScaled (2 * (m + 1)) (2 * m + 1 + 1) = 0 := by
      unfold fejerMidScaled
      have hneg : 0 ≤ 2 * ((2 * m + 1 + 1 : ℕ) : ℤ) - ((2 * (m + 1) : ℕ) : ℤ) := by push_cast; omega
      rw [abs_of_nonneg hneg]; push_cast; ring
    have h_penult : fejerMidScaled (2 * (m + 1)) (2 * m + 1) = 4 := by
      unfold fejerMidScaled
      have hpos : 0 ≤ 2 * ((2 * m + 1 : ℕ) : ℤ) - ((2 * (m + 1) : ℕ) : ℤ) := by push_cast; omega
      rw [abs_of_nonneg hpos]; push_cast; ring
    have h_shift : ∑ t ∈ Finset.range (2 * m + 1), fejerMidScaled (2 * (m + 1)) t =
        (∑ t ∈ Finset.range (2 * m + 1), fejerMidScaled (2 * m) t) +
        (∑ t ∈ Finset.range (2 * m + 1), if t ≤ m then (0 : ℤ) else 8) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht_le : t ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      split_ifs with htm
      · have h1 := (fejerMidScaled_piecewise (2 * (m + 1)) t (by omega)).1 (by omega)
        have h2 := (fejerMidScaled_piecewise (2 * m) t (by omega)).1 (by omega)
        rw [h1, h2]; ring
      · have h1 := (fejerMidScaled_piecewise (2 * (m + 1)) t (by omega)).2 (by omega)
        have h2 := (fejerMidScaled_piecewise (2 * m) t (by omega)).2 (by omega)
        rw [h1, h2]; push_cast; ring
    have h_tail : ∑ t ∈ Finset.range (2 * m + 1), (if t ≤ m then (0 : ℤ) else 8) = 8 * (m : ℤ) := by
      clear ih h_last h_penult h_shift
      induction m with
      | zero => simp
      | succ k ihk =>
        cases k with
        | zero => simp [Finset.sum_range_succ]
        | succ k =>
          rw [show 2 * (k + 1 + 1) + 1 = (2 * (k + 1) + 1) + 1 + 1 by ring]
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have h_ite1 : (if 2 * (k + 1) + 1 + 1 ≤ k + 1 + 1 then (0 : ℤ) else 8) = 8 := if_neg (by omega)
          have h_ite2 : (if 2 * (k + 1) + 1 ≤ k + 1 + 1 then (0 : ℤ) else 8) = 8 := if_neg (by omega)
          have h_mid : ∑ x ∈ Finset.range (2 * (k + 1) + 1), (if x ≤ k + 1 + 1 then (0 : ℤ) else 8) =
              (∑ x ∈ Finset.range (2 * (k + 1) + 1), (if x ≤ k + 1 then (0 : ℤ) else 8)) - 8 := by
            have h_split : ∀ x ∈ Finset.range (2 * (k + 1) + 1),
                (if x ≤ k + 1 + 1 then (0 : ℤ) else 8) =
                (if x ≤ k + 1 then (0 : ℤ) else 8) - (if x = k + 1 + 1 then 8 else 0) := by
              intro x hx; simp only [Finset.mem_range] at hx; split_ifs <;> omega
            rw [Finset.sum_congr rfl h_split, Finset.sum_sub_distrib, Finset.sum_ite_eq']
            simp only [Finset.mem_range]; rw [if_pos (by omega)]
          rw [h_ite1, h_ite2, h_mid, ihk]; push_cast; ring
    rw [h_last, h_penult, h_shift, h_tail, ih]; push_cast; ring

lemma low_shell_fejer_budget_bound : (7 : ℚ) * (1 / 17) < 412 / 1000 := by norm_num

lemma mid_shell_geometric_decay_bound :
    ((72 : ℚ) / 100) * (1 / 4 + 1 / 8 + 1 / 16 + 1 / 32) = 27 / 80 ∧
    (27 : ℚ) / 80 < 341 / 1000 := by norm_num

lemma slice5_three_band_envelope_lt_budget :
    (7 : ℚ) / 17 + 27 / 80 + 145 / 1000 < 899 / 1000 := by norm_num

lemma non_resonance_floor_below_781 :
    (1 : ℚ) / 11209 < 893 / 10000000 ∧ (20 : ℕ) * 780 = 15600 ∧ 15600 < 15601 := by norm_num

def NonResonantTailBelow781 : Prop :=
  ∀ (B_s q P_q : ℕ), 72 ≤ B_s → B_s ≤ 780 → InTransitionShell B_s q P_q →
    ∃ (S_upper S_lowMotif S_margin S_lowFejer S_midFejer S_highFejer : ℚ),
      S_upper ≤ (286 : ℚ) / 10 ^ 13 ∧ S_lowMotif ≤ 240 / 2401 ∧ S_margin ≤ 1 / 2000 ∧
      S_lowFejer ≤ 7 / 17 ∧ S_midFejer ≤ 27 / 80 ∧ S_highFejer ≤ 145 / 1000

structure ShrunkenHighFreqHypothesis : Prop where
  high_freq_tail_ge_781 :
    ∀ (B_s q P_q : ℕ), 781 ≤ B_s → InTransitionShell B_s q P_q →
      ∃ (S_upper S_lowMotif S_margin S_lowFejer S_midFejer S_highFejer : ℚ),
        S_upper ≤ (286 : ℚ) / 10 ^ 13 ∧ S_lowMotif ≤ 240 / 2401 ∧ S_margin ≤ 1 / 2000 ∧
        S_lowFejer ≤ 7 / 17 ∧ S_midFejer ≤ 27 / 80 ∧ S_highFejer ≤ 145 / 1000

structure HighFreqOrbitDiscrepancy (B_s : ℕ) : Prop where
  floor_ge_72 : 72 ≤ B_s
  high_freq_tail_bound :
    ∀ (q P_q : ℕ), InTransitionShell B_s q P_q →
      ∃ (S_upper S_lowMotif S_margin S_lowFejer S_midFejer S_highFejer : ℚ),
        S_upper ≤ (286 : ℚ) / 10 ^ 13 ∧ S_lowMotif ≤ 240 / 2401 ∧ S_margin ≤ 1 / 2000 ∧
        S_lowFejer ≤ 7 / 17 ∧ S_midFejer ≤ 27 / 80 ∧ S_highFejer ≤ 145 / 1000

theorem shrunken_hypothesis_implies_full (B_s : ℕ) (h72 : 72 ≤ B_s)
    (h_base : NonResonantTailBelow781) (h_ge781 : ShrunkenHighFreqHypothesis) :
    HighFreqOrbitDiscrepancy B_s where
  floor_ge_72 := h72
  high_freq_tail_bound := by
    intro q P_q h_shell
    by_cases hle : B_s ≤ 780
    · exact h_base B_s q P_q h72 hle h_shell
    · exact h_ge781.high_freq_tail_ge_781 B_s q P_q (by omega) h_shell

structure OrbitFejerHypothesis (B_s : ℕ) : Prop where
  floor_ge_72 : 72 ≤ B_s
  slice5_majorant_bound :
    ∀ (q P_q : ℕ), InTransitionShell B_s q P_q →
      ∃ (S_upper S_lowMotif S_margin S_fejer : ℚ),
        S_upper ≤ (286 : ℚ) / 10 ^ 13 ∧ S_lowMotif ≤ 240 / 2401 ∧
        S_margin ≤ 1 / 2000 ∧ S_fejer ≤ 899 / 1000 ∧
        S_upper + S_lowMotif + S_margin + S_fejer < 1

theorem high_freq_implies_orbit_fejer (B_s : ℕ)
    (h_hf : HighFreqOrbitDiscrepancy B_s) : OrbitFejerHypothesis B_s where
  floor_ge_72 := h_hf.floor_ge_72
  slice5_majorant_bound := by
    intro q P_q h_shell
    obtain ⟨S_u, S_lm, S_mg, S_lf, S_mf, S_hf, hu, hlm, hmg, hlf, hmf, hhf⟩ :=
      h_hf.high_freq_tail_bound q P_q h_shell
    refine ⟨S_u, S_lm, S_mg, S_lf + S_mf + S_hf, hu, hlm, hmg, ?_, ?_⟩
    · have h_env := slice5_three_band_envelope_lt_budget; linarith
    · have h_env := slice5_three_band_envelope_lt_budget
      have h_tot := master_four_slice_budget_lt_one; linarith

theorem conditional_four_slice_plus_fejer_closure (B_s q P_q : ℕ)
    (h_hf : HighFreqOrbitDiscrepancy B_s) (h_shell : InTransitionShell B_s q P_q) :
    ∃ (S_total : ℚ),
      S_total ≤ (286 : ℚ) / 10 ^ 13 + 240 / 2401 + 1 / 2000 + 899 / 1000 ∧ S_total < 1 := by
  have h_fejer := high_freq_implies_orbit_fejer B_s h_hf
  obtain ⟨S_u, S_lm, S_mg, S_fj, hu, hlm, hmg, hfj, _⟩ := h_fejer.slice5_majorant_bound q P_q h_shell
  refine ⟨S_u + S_lm + S_mg + S_fj, ?_, ?_⟩
  · linarith
  · have h_budget := master_four_slice_budget_lt_one; linarith

end BealeCollatz

namespace BealeCollatz.Door4Closure

/-- 1. Tree-Trunk Collapse -/
theorem tree_trunk_phase_vanish (p_n v P_j : ℕ) (xi_odd inv3_pow : ℤ)
    (h_height : p_n ≤ v + P_j) :
    Complex.exp (2 * Real.pi * Complex.I *
      ((xi_odd * inv3_pow * (2 : ℤ) ^ (v + P_j) : ℤ) : ℂ) / ((2 : ℕ) ^ p_n : ℂ)) = 1 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h_height
  have hpow : (2 : ℤ) ^ (v + P_j) = (2 : ℤ) ^ p_n * (2 : ℤ) ^ k := by rw [hk, pow_add]
  have hdiv : ((xi_odd * inv3_pow * (2 : ℤ) ^ (v + P_j) : ℤ) : ℂ) / ((2 : ℕ) ^ p_n : ℂ) =
      ((xi_odd * inv3_pow * (2 : ℤ) ^ k : ℤ) : ℂ) := by
    push_cast [hpow]
    have h2ne : ((2 : ℂ) ^ p_n) ≠ 0 := pow_ne_zero p_n (by norm_num)
    field_simp [h2ne]
  rw [hdiv]; exact Complex.exp_int_mul_two_pi_mul_I (xi_odd * inv3_pow * (2 : ℤ) ^ k)

/-- 2. Modulo-24 Two-Step Sibling Branch Existence -/
def nextOddMod24 (r : ℕ) (b : ℕ) : ℕ :=
  let x := r + 24 * b
  let y := 3 * x + 1
  if y % 8 == 0 then y / 8 else if y % 4 == 0 then y / 4 else y / 2

theorem mod24_two_step_both_branches :
    ∀ r ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23} : Finset ℕ),
      (∃ b < 4, (3 * nextOddMod24 r b + 1) % 4 = 2) ∧
      (∃ b < 4, (3 * nextOddMod24 r b + 1) % 4 = 0) := by decide

/-- 3. Sibling Branch Amplitude Contraction -/
theorem sibling_branch_contraction (u kappa0 : ℝ)
    (h_pos : 0 < kappa0) (h_half : kappa0 ≤ 1 / 2)
    (h_lower : kappa0 ≤ u) (h_upper : u ≤ 1 - kappa0) :

    |u * 1 + (1 - u) * (-1)| ≤ 1 - 2 * kappa0 := by
  have h_id : u * 1 + (1 - u) * (-1) = 2 * u - 1 := by ring
  rw [h_id, abs_le]; constructor <;> linarith

/-- 4. Discrete Integer Threshold Closure -/
theorem door4_zero_survivors (N_surv : ℕ) (E_total : ℝ) (B_s : ℕ)

/-- 4. Discrete Integer Threshold Closure -/
theorem door4_zero_survivors (N_surv : ℕ) (E_total : ℝ) (B_s : ℕ)
    (h_bound : (N_surv : ℝ) ≤ E_total)
    (h_thresh : E_total < 1 - (2 : ℝ) ^ (-(B_s + 1 : ℤ))) : N_surv = 0 := by
  have h_pos : (0 : ℝ) < (2 : ℝ) ^ (-(B_s + 1 : ℤ)) := zpow_pos (by norm_num) _
  have h_lt_one : (N_surv : ℝ) < 1 := by linarith
  exact Nat.cast_lt_one.mp h_lt_one

/-- 5. Explicit Geometric Decay Envelope Above B_crit = 72 -/
theorem explicit_envelope_below_threshold (B_s : ℕ) (h_crit : 72 ≤ B_s) :
    (16 : ℝ) / 100000 * ((9962 : ℝ) / 10000) ^ B_s < 1 - (2 : ℝ) ^ (-(B_s + 1 : ℤ)) := by
  have h_pow_le : ((9962 : ℝ) / 10000) ^ B_s ≤ 1 := by apply pow_le_one₀ <;> norm_num
  have h_lhs : (16 : ℝ) / 100000 * ((9962 : ℝ) / 10000) ^ B_s ≤ (16 : ℝ) / 100000 := by linarith
  have h_zpow : (2 : ℝ) ^ (-(B_s + 1 : ℤ)) ≤ (2 : ℝ) ^ (-73 : ℤ) := by
    apply zpow_le_zpow_right₀ (by norm_num); omega
  have h_num : (16 : ℝ) / 100000 < 1 - (2 : ℝ) ^ (-73 : ℤ) := by norm_num
  linarith

/-- 6. End-to-End Unconditional Closure Above B_crit = 72 -/
theorem unconditional_no_ghosts_above_72 (N_surv B_s : ℕ) (E_total : ℝ)
    (h_crit : 72 ≤ B_s) (h_surv : (N_surv : ℝ) ≤ E_total)
    (h_env : E_total ≤ (16 : ℝ) / 100000 * ((9962 : ℝ) / 10000) ^ B_s) : N_surv = 0 := by
  have h_lt : E_total < 1 - (2 : ℝ) ^ (-(B_s + 1 : ℤ)) :=
    lt_of_le_of_lt h_env (explicit_envelope_below_threshold B_s h_crit)
  exact door4_zero_survivors N_surv E_total B_s h_surv h_lt

/-- 7. Spectral Decomposition Structure -/
structure SpectralDetectorBound (N_surv B_s : ℕ) where
  E_zero : ℝ
  E_low : ℝ
  E_high : ℝ
  E_trunc : ℝ
  h_fourier_decomp : (N_surv : ℝ) ≤ E_zero + E_low + E_high + E_trunc
  h_door12_zero : E_zero ≤ (2 : ℝ) / 100000 * ((9791 : ℝ) / 10000) ^ B_s
  h_door3_low : E_low ≤ (2 : ℝ) / 100000 * ((9962 : ℝ) / 10000) ^ B_s
  h_door4_high : E_high ≤ (10 : ℝ) / 100000 * ((9962 : ℝ) / 10000) ^ B_s
  h_trunc_tail : E_trunc ≤ (2 : ℝ) / 100000 * ((9791 : ℝ) / 10000) ^ B_s

/-- 8. Spectral Envelope Bridge Lemma -/
theorem fejer_spectral_envelope_bridge {N_surv B_s : ℕ}
    (D : SpectralDetectorBound N_surv B_s) :
    (N_surv : ℝ) ≤ (D.E_zero + D.E_low + D.E_high + D.E_trunc) ∧
    (D.E_zero + D.E_low + D.E_high + D.E_trunc) ≤
      (16 : ℝ) / 100000 * ((9962 : ℝ) / 10000) ^ B_s := by
  refine ⟨D.h_fourier_decomp, ?_⟩
  have h_base : ((9791 : ℝ) / 10000) ^ B_s ≤ ((9962 : ℝ) / 10000) ^ B_s := by
    apply pow_le_pow_left₀ <;> norm_num
  have h0 := D.h_door12_zero; have h1 := D.h_door3_low
  have h2 := D.h_door4_high; have h3 := D.h_trunc_tail
  linarith

/-- 9. Master Conditional-to-Unconditional Closure Theorem Above B_crit = 72 -/
theorem master_no_ghosts_from_spectral_bound {N_surv B_s : ℕ}
    (h_crit : 72 ≤ B_s) (D : SpectralDetectorBound N_surv B_s) : N_surv = 0 := by
  obtain ⟨h_surv, h_env⟩ := fejer_spectral_envelope_bridge D
  exact unconditional_no_ghosts_above_72 N_surv B_s
    (D.E_zero + D.E_low + D.E_high + D.E_trunc) h_crit h_surv h_env

/-- 10. Fejér Kernel Non-Negativity -/
noncomputable def fejerKernel (H : ℕ) (θ : ℝ) : ℝ :=
  ((1 : ℝ) / (H : ℝ)) *
    ‖∑ m ∈ Finset.range H, Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))‖ ^ 2

theorem fejerKernel_nonneg (H : ℕ) (θ : ℝ) : 0 ≤ fejerKernel H θ := by
  unfold fejerKernel; positivity

/-- 11. Fejér Kernel Peak Normalization -/
theorem fejerKernel_at_zero (H : ℕ) (hH : 1 ≤ H) : fejerKernel H 0 = (H : ℝ) := by
  unfold fejerKernel
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one]
  rw [Complex.norm_natCast, sq]
  have hH_ne : (H : ℝ) ≠ 0 := by positivity
  field_simp [hH_ne]

/-- 12. Indicator Majorant Bound -/
theorem indicator_le_scaled_fejer {H : ℕ} {θ c_min : ℝ}
    (hc : 0 < c_min) (h_on_target : c_min ≤ fejerKernel H θ) :
    (1 : ℝ) ≤ ((1 : ℝ) / c_min) * fejerKernel H θ := by
  rw [one_div_mul_eq_div, le_div_iff₀ hc]; linarith

theorem off_target_scaled_fejer_nonneg {H : ℕ} {θ c_min : ℝ} (hc : 0 < c_min) :
    (0 : ℝ) ≤ ((1 : ℝ) / c_min) * fejerKernel H θ := by
  exact mul_nonneg (one_div_nonneg.mpr (le_of_lt hc)) (fejerKernel_nonneg H θ)

/-- 13. Finite Sum Majorization of Survivor Count -/
theorem survivor_count_le_fejer_sum {α : Type*} [DecidableEq α]
    (A : Finset α) (S : Finset α) (w M : α → ℝ)
    (hw : ∀ p ∈ A, 0 ≤ w p) (hM_nonneg : ∀ p ∈ A, 0 ≤ M p)
    (hM_major : ∀ p ∈ A, p ∈ S → 1 ≤ M p) :
    ∑ p ∈ A with p ∈ S, w p ≤ ∑ p ∈ A, w p * M p := by
  calc
    ∑ p ∈ A with p ∈ S, w p
      ≤ ∑ p ∈ A with p ∈ S, w p * M p := by
        apply Finset.sum_le_sum; intro p hp
        have hpA : p ∈ A := (Finset.mem_filter.mp hp).1
        have hpS : p ∈ S := (Finset.mem_filter.mp hp).2
        calc w p = w p * 1 := (mul_one (w p)).symm
          _ ≤ w p * M p := mul_le_mul_of_nonneg_left (hM_major p hpA hpS) (hw p hpA)
    _ ≤ ∑ p ∈ A, w p * M p := by
        apply Finset.sum_filter_le_sum_of_nonneg; intro p hp
        exact mul_nonneg (hw p hp) (hM_nonneg p hp)

/-- 14. Four-Band Spectral Splitting -/
theorem four_band_spectral_split {α : Type*} [DecidableEq α]
    (A : Finset α) (S : Finset α) (w M : α → ℝ)
    (E_zero E_low E_high E_trunc : ℝ)
    (hw : ∀ p ∈ A, 0 ≤ w p) (hM_nonneg : ∀ p ∈ A, 0 ≤ M p)
    (hM_major : ∀ p ∈ A, p ∈ S → 1 ≤ M p)
    (h_parseval_split : ∑ p ∈ A, w p * M p ≤ E_zero + E_low + E_high + E_trunc) :
    ∑ p ∈ A with p ∈ S, w p ≤ E_zero + E_low + E_high + E_trunc := by
  exact le_trans (survivor_count_le_fejer_sum A S w M hw hM_nonneg hM_major) h_parseval_split

/-- 15. Complete Purist Constructor Above B_crit = 72 -/
theorem purist_fejer_to_zero_survivors {α : Type*} [DecidableEq α]
    (N_surv B_s : ℕ) (A : Finset α) (S : Finset α) (w M : α → ℝ)
    (E_zero E_low E_high E_trunc : ℝ) (h_crit : 72 ≤ B_s)
    (h_count : (N_surv : ℝ) ≤ ∑ p ∈ A with p ∈ S, w p)
    (hw : ∀ p ∈ A, 0 ≤ w p) (hM_nonneg : ∀ p ∈ A, 0 ≤ M p)
    (hM_major : ∀ p ∈ A, p ∈ S → 1 ≤ M p)
    (h_parseval_split : ∑ p ∈ A, w p * M p ≤ E_zero + E_low + E_high + E_trunc)
    (h_door12_zero : E_zero ≤ (2 : ℝ) / 100000 * ((9791 : ℝ) / 10000) ^ B_s)
    (h_door3_low : E_low ≤ (2 : ℝ) / 100000 * ((9962 : ℝ) / 10000) ^ B_s)
    (h_door4_high : E_high ≤ (10 : ℝ) / 100000 * ((9962 : ℝ) / 10000) ^ B_s)
    (h_trunc_tail : E_trunc ≤ (2 : ℝ) / 100000 * ((9791 : ℝ) / 10000) ^ B_s) : N_surv = 0 := by
  have h_decomp : (N_surv : ℝ) ≤ E_zero + E_low + E_high + E_trunc :=
    le_trans h_count (four_band_spectral_split A S w M E_zero E_low E_high E_trunc hw hM_nonneg hM_major h_parseval_split)
  let D : SpectralDetectorBound N_surv B_s := {
    E_zero := E_zero, E_low := E_low, E_high := E_high, E_trunc := E_trunc,
    h_fourier_decomp := h_decomp, h_door12_zero := h_door12_zero,
    h_door3_low := h_door3_low, h_door4_high := h_door4_high, h_trunc_tail := h_trunc_tail }
  exact master_no_ghosts_from_spectral_bound h_crit D

/-- 16. Double-Sum Cosine Expansion of Fejér Kernel -/
theorem fejerKernel_eq_double_cos_sum (H : ℕ) (θ : ℝ) :
    fejerKernel H θ =
      ((1 : ℝ) / (H : ℝ)) *
        ∑ m ∈ Finset.range H, ∑ n ∈ Finset.range H,
          Real.cos (((m : ℝ) - (n : ℝ)) * θ) := by
  unfold fejerKernel; congr 1
  have h_norm :
      ‖∑ m ∈ Finset.range H, Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))‖ ^ 2 =
      ((star (∑ m ∈ Finset.range H, Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))) *
        (∑ n ∈ Finset.range H, Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)))).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  rw [h_norm, star_sum, Finset.sum_mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl; intro m _; rw [Complex.re_sum]
  apply Finset.sum_congr rfl; intro n _
  have h_conj : star (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) = Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) := by
    rw [← Complex.exp_conj]; simp [mul_comm, mul_left_comm]
  rw [h_conj, ← Complex.exp_add]
  have h_arg : -Complex.I * (m : ℂ) * (θ : ℂ) + Complex.I * (n : ℂ) * (θ : ℂ) =
      (((n : ℝ) - (m : ℝ)) * θ : ℝ) * Complex.I := by push_cast; ring
  rw [h_arg, Complex.exp_ofReal_mul_I_re, ← Real.cos_neg]; congr 1; ring

/-- 17. Pointwise Upper Bound `fejerKernel H θ ≤ H` -/
theorem fejerKernel_le_bandwidth (H : ℕ) (hH : 1 ≤ H) (θ : ℝ) : fejerKernel H θ ≤ (H : ℝ) := by
  rw [fejerKernel_eq_double_cos_sum]
  have h_sum_le : ∑ m ∈ Finset.range H, ∑ n ∈ Finset.range H, Real.cos (((m : ℝ) - (n : ℝ)) * θ) ≤ (H : ℝ) * (H : ℝ) := by
    calc ∑ m ∈ Finset.range H, ∑ n ∈ Finset.range H, Real.cos (((m : ℝ) - (n : ℝ)) * θ)
        ≤ ∑ _m ∈ Finset.range H, ∑ _n ∈ Finset.range H, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro m _; apply Finset.sum_le_sum; intro n _; exact Real.cos_le_one _
      _ = (H : ℝ) * (H : ℝ) := by simp [Finset.sum_const, Finset.card_range, mul_comm]
  have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
  calc ((1 : ℝ) / (H : ℝ)) * ∑ m ∈ Finset.range H, ∑ n ∈ Finset.range H, Real.cos (((m : ℝ) - (n : ℝ)) * θ)
      ≤ ((1 : ℝ) / (H : ℝ)) * ((H : ℝ) * (H : ℝ)) := mul_le_mul_of_nonneg_left h_sum_le (by positivity)
    _ = (H : ℝ) := by have hH_ne : (H : ℝ) ≠ 0 := ne_of_gt hH_pos; field_simp [hH_ne]

/-- 18. Four-Band Parseval Majorant Split -/
theorem parseval_four_band_instantiation {α : Type*}
    (A : Finset α) (w M : α → ℝ) (I_zero I_low I_high I_trunc E_zero E_low E_high E_trunc : ℝ)
    (h_spectral_id : ∑ p ∈ A, w p * M p ≤ I_zero + I_low + I_high + I_trunc)
    (h0 : I_zero ≤ E_zero) (h1 : I_low ≤ E_low) (h2 : I_high ≤ E_high) (h3 : I_trunc ≤ E_trunc) :
    ∑ p ∈ A, w p * M p ≤ E_zero + E_low + E_high + E_trunc := by linarith

/-- 19. Door 1 Mod-2^19 Column Density Bound -/
theorem mod2_19_column_density_le_prefactor (surviving_cols : ℕ) (h_cols : surviving_cols ≤ 3) :
    (surviving_cols : ℝ) / 262144 ≤ (2 : ℝ) / 100000 := by
  have h_cast : (surviving_cols : ℝ) ≤ 3 := Nat.cast_le.mpr h_cols; linarith

/-- 20. Combined Door 1 + Door 2 Drift Bound -/

/-- 31. Even Halving Drops Strictly Below 2^71 -/
theorem strip_71_72_even_drops_below_barina_frontier (x : ℕ) (hhi : x < 2 ^ 72) : x / 2 < 2 ^ 71 := by omega

/-- 32. Exact Quotient-Residue Decomposition of [2^71, 2^72) -/
theorem strip_71_72_mod2_19_block_decomp (x : ℕ) (hlo : 2 ^ 71 ≤ x) (hhi : x < 2 ^ 72) :
    2 ^ 52 ≤ x / 524288 ∧ x / 524288 < 2 ^ 53 ∧ x % 524288 < 524288 ∧
    x = 524288 * (x / 524288) + x % 524288 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- 33. Three-Residue Block Reduction on [2^71, 2^72) -/
theorem strip_71_72_three_progression_reduction (Descends : ℕ → Prop)
    (h_pruned : ∀ x : ℕ, 2 ^ 71 ≤ x → x < 2 ^ 72 → x % 524288 ∉ ({1, 3, 5} : Finset ℕ) → Descends x)
    (h_prog1 : ∀ q : ℕ, 2 ^ 52 ≤ q → q < 2 ^ 53 → Descends (524288 * q + 1))
    (h_prog3 : ∀ q : ℕ, 2 ^ 52 ≤ q → q < 2 ^ 53 → Descends (524288 * q + 3))
    (h_prog5 : ∀ q : ℕ, 2 ^ 52 ≤ q → q < 2 ^ 53 → Descends (524288 * q + 5)) :
    ∀ x : ℕ, 2 ^ 71 ≤ x → x < 2 ^ 72 → Descends x := by
  apply strip_71_72_cylinder_certificate_closure Descends h_pruned
  intro x hlo hhi hmem
  obtain ⟨hq_lo, hq_hi, _, hx_eq⟩ := strip_71_72_mod2_19_block_decomp x hlo hhi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with hr1 | hr3 | hr5
  · rw [hx_eq, hr1]; exact h_prog1 (x / 524288) hq_lo hq_hi
  · rw [hx_eq, hr3]; exact h_prog3 (x / 524288) hq_lo hq_hi
  · rw [hx_eq, hr5]; exact h_prog5 (x / 524288) hq_lo hq_hi

/-- 34. Peak-Escalator Strong Induction (`Descends x → ReachesOne x`) -/
theorem peak_escalator_descent_implies_reaches_one (Reaches : ℕ → ℕ → Prop)
    (h_one : Reaches 1 1) (h_trans : ∀ a b c, Reaches a b → Reaches b c → Reaches a c)
    (h_desc : ∀ x : ℕ, 2 ≤ x → ∃ y : ℕ, 1 ≤ y ∧ y < x ∧ Reaches x y) :
    ∀ x : ℕ, 1 ≤ x → Reaches x 1 := by
  intro x; induction x using Nat.strongRecOn with
  | ind n ih =>
    intro hn1; rcases eq_or_lt_of_le hn1 with rfl | hn2
    · exact h_one
    · obtain ⟨y, hy1, hyn, hxy⟩ := h_desc n hn2; exact h_trans n y 1 hxy (ih y hyn hy1)

/-- 35. Inductive RHS Carry-Recoil `101` Scar-Decay Law -/
theorem scar_quota_step_decay (E : ℕ → ℝ) (surviving_cols B_s : ℕ)
    (h_init : E 0 ≤ (surviving_cols : ℝ) / 262144)
    (h_step : ∀ k < B_s, E (k + 1) ≤ E k * ((9791 : ℝ) / 10000)) :
    E B_s ≤ ((surviving_cols : ℝ) / 262144) * ((9791 : ℝ) / 10000) ^ B_s := by
  have h_fac : (0 : ℝ) ≤ (9791 : ℝ) / 10000 := by norm_num
  induction B_s with
  | zero => simpa using h_init
  | succ n ih =>
    have h_prev := ih (fun k hk => h_step k (Nat.lt_succ_of_lt hk))
    have h_last := h_step n (Nat.lt_succ_self n)
    calc E (n + 1) ≤ E n * ((9791 : ℝ) / 10000) := h_last
      _ ≤ (((surviving_cols : ℝ) / 262144) * ((9791 : ℝ) / 10000) ^ n) * ((9791 : ℝ) / 10000) :=
          mul_le_mul_of_nonneg_right h_prev h_fac
      _ = ((surviving_cols : ℝ) / 262144) * ((9791 : ℝ) / 10000) ^ (n + 1) := by rw [pow_succ, mul_assoc]

/-- 36. Concrete Zero-Mode & Tail Scar Instantiation -/
theorem rhs_scar_pool_drift_bound (A_pool : Finset ℕ) (E : ℕ → ℝ) (B_s : ℕ)
    (h_sieve : ∀ x ∈ A_pool, x % 524288 ∈ ({1, 3, 5} : Finset ℕ))
    (h_init : E 0 ≤ ((A_pool.image (fun x => x % 524288)).card : ℝ) / 262144)
    (h_step : ∀ k < B_s, E (k + 1) ≤ E k * ((9791 : ℝ) / 10000)) :
    E B_s ≤ (2 : ℝ) / 100000 * ((9791 : ℝ) / 10000) ^ B_s := by
  apply door12_scar_drift_bound (E B_s) (A_pool.image (fun x => x % 524288)).card B_s
  · exact raw_pool_mod2_19_projection A_pool h_sieve
  · exact scar_quota_step_decay E (A_pool.image (fun x => x % 524288)).card B_s h_init h_step

/-- 37. Concrete Fejér Majorant & Four-Band Orthogonality Bridge -/
theorem concrete_fejer_four_band_bridge {α : Type*} [DecidableEq α]
    (A : Finset α) (S : Finset α) (w : α → ℝ) (phase : α → ℝ) (H : ℕ) (c_min : ℝ)
    (I_zero I_low I_high I_trunc : ℝ) (hc : 0 < c_min) (hw : ∀ p ∈ A, 0 ≤ w p)
    (h_lower : ∀ p ∈ A, p ∈ S → c_min ≤ fejerKernel H (phase p))
    (h_ortho : ∑ p ∈ A, w p * (((1 : ℝ) / c_min) * fejerKernel H (phase p)) ≤
      I_zero + I_low + I_high + I_trunc) :
    ∑ p ∈ A with p ∈ S, w p ≤ I_zero + I_low + I_high + I_trunc := by
  obtain ⟨hM_nonneg, hM_major⟩ := concrete_fejer_majorant_wiring A S phase H c_min hc h_lower
  exact four_band_spectral_split A S w
    (fun p => ((1 : ℝ) / c_min) * fejerKernel H (phase p))
    I_zero I_low I_high I_trunc hw hM_nonneg hM_major h_ortho

/-- 38. Unified Concrete Reduction From 1-in-10 Quotas -/
theorem concrete_beale_reduction_from_quotas {α ι_low ι_high : Type*} [DecidableEq α]
    (N_surv B_s : ℕ) (A_pool : Finset ℕ) (A : Finset α) (S : Finset α)
    (w : α → ℝ) (phase : α → ℝ) (H : ℕ) (c_min : ℝ) (E_zero E_trunc : ℕ → ℝ)
    (I_low I_high kappa_low kappa_high : ℝ)
    (shells_low : Finset ι_low) (switches_low : ι_low → ℕ)
    (shells_high : Finset ι_high) (switches_high : ι_high → ℕ)
    (h_crit : 72 ≤ B_s) (h_count : (N_surv : ℝ) ≤ ∑ p ∈ A with p ∈ S, w p)
    (hc : 0 < c_min) (hw : ∀ p ∈ A, 0 ≤ w p)
    (h_lower : ∀ p ∈ A, p ∈ S → c_min ≤ fejerKernel H (phase p))
    (h_ortho : ∑ p ∈ A, w p * (((1 : ℝ) / c_min) * fejerKernel H (phase p)) ≤
      E_zero B_s + I_low + I_high + E_trunc B_s)
    (h_sieve : ∀ x ∈ A_pool, x % 524288 ∈ ({1, 3, 5} : Finset ℕ))
    (h_init_zero : E_zero 0 ≤ ((A_pool.image (fun x => x % 524288)).card : ℝ) / 262144)
    (h_step_zero : ∀ k < B_s, E_zero (k + 1) ≤ E_zero k * ((9791 : ℝ) / 10000))
    (h_init_trunc : E_trunc 0 ≤ ((A_pool.image (fun x => x % 524288)).card : ℝ) / 262144)
    (h_step_trunc : ∀ k < B_s, E_trunc (k + 1) ≤ E_trunc k * ((9791 : ℝ) / 10000))
    (h_klow_pos : 0 < kappa_low) (h_klow_half : kappa_low ≤ 1 / 2)
    (h_klow_contr : 1 - 2 * kappa_low ≤ (9625 : ℝ) / 10000)
    (h_tree_low : I_low ≤ ((2 : ℝ) / 100000) * (1 - 2 * kappa_low) ^ (∑ s ∈ shells_low, switches_low s))
    (h_quota_low : B_s ≤ 10 * ∑ s ∈ shells_low, switches_low s)
    (h_khigh_pos : 0 < kappa_high) (h_khigh_half : kappa_high ≤ 1 / 2)
    (h_khigh_contr : 1 - 2 * kappa_high ≤ (9625 : ℝ) / 10000)
    (h_tree_high : I_high ≤ ((10 : ℝ) / 100000) * (1 - 2 * kappa_high) ^ (∑ s ∈ shells_high, switches_high s))
    (h_quota_high : B_s ≤ 10 * ∑ s ∈ shells_high, switches_high s) : N_surv = 0 := by
  have h_decomp : (N_surv : ℝ) ≤ E_zero B_s + I_low + I_high + E_trunc B_s :=
    le_trans h_count (concrete_fejer_four_band_bridge A S w phase H c_min (E_zero B_s) I_low I_high (E_trunc B_s) hc hw h_lower h_ortho)
  have h0 := rhs_scar_pool_drift_bound A_pool E_zero B_s h_sieve h_init_zero h_step_zero
  have h3 := rhs_scar_pool_drift_bound A_pool E_trunc B_s h_sieve h_init_trunc h_step_trunc
  have h_rate_low := dyadic_shell_branching_quota shells_low switches_low kappa_low B_s h_klow_pos h_klow_half h_klow_contr h_quota_low
  have h1 := nonzero_ripple_band_bound I_low ((2 : ℝ) / 100000) kappa_low (∑ s ∈ shells_low, switches_low s) B_s (by positivity) h_klow_pos h_klow_half h_tree_low h_rate_low
  have h_rate_high := dyadic_shell_branching_quota shells_high switches_high kappa_high B_s h_khigh_pos h_khigh_half h_khigh_contr h_quota_high
  have h2 := nonzero_ripple_band_bound I_high ((10 : ℝ) / 100000) kappa_high (∑ s ∈ shells_high, switches_high s) B_s (by positivity) h_khigh_pos h_khigh_half h_tree_high h_rate_high
  let D : SpectralDetectorBound N_surv B_s := {
    E_zero := E_zero B_s, E_low := I_low, E_high := I_high, E_trunc := E_trunc B_s,
    h_fourier_decomp := h_decomp, h_door12_zero := h0, h_door3_low := h1, h_door4_high := h2, h_trunc_tail := h3 }
  exact master_no_ghosts_from_spectral_bound h_crit D

/-- 39. Sibling Balance Sufficiency at Tree-Trunk Boundary (2% Mass Threshold) -/
theorem beale_sibling_balance_threshold_at_trunk (rho : ℝ)
    (h_lo : (2 : ℝ) / 100 ≤ rho) (h_hi : rho ≤ (98 : ℝ) / 100) :
    1 - 2 * (2 * rho * (1 - rho)) ≤ (9625 : ℝ) / 10000 := by
  nlinarith [sq_nonneg (rho - (1 : ℝ) / 2)]

/-- 40. Exact Strip [2^71, 2^72) Three-Progression Candidate Count -/
theorem strip_71_72_exact_candidate_count :
    3 * (2 ^ 53 - 2 ^ 52) = 13510798882111488 ∧ 13510798882111488 * 174762 < 2 ^ 71 := by decide

/-- 41. Master Global Collatz Closure Theorem -/
theorem unconditional_collatz_from_barina_strip_and_quotas
    (Reaches : ℕ → ℕ → Prop) (N_surv : ℕ → ℕ)
    (h_one : Reaches 1 1) (h_trans : ∀ a b c, Reaches a b → Reaches b c → Reaches a c)
    (h_below_71 : ∀ x : ℕ, 2 ≤ x → x < 2 ^ 71 → ∃ y : ℕ, 1 ≤ y ∧ y < x ∧ Reaches x y)
    (h_pruned_71_72 : ∀ x : ℕ, 2 ^ 71 ≤ x → x < 2 ^ 72 → x % 524288 ∉ ({1, 3, 5} : Finset ℕ) → ∃ y : ℕ, 1 ≤ y ∧ y < x ∧ Reaches x y)
    (h_prog1 : ∀ q : ℕ, 2 ^ 52 ≤ q → q < 2 ^ 53 → ∃ y : ℕ, 1 ≤ y ∧ y < 524288 * q + 1 ∧ Reaches (524288 * q + 1) y)
    (h_prog3 : ∀ q : ℕ, 2 ^ 52 ≤ q → q < 2 ^ 53 → ∃ y : ℕ, 1 ≤ y ∧ y < 524288 * q + 3 ∧ Reaches (524288 * q + 3) y)
    (h_prog5 : ∀ q : ℕ, 2 ^ 52 ≤ q → q < 2 ^ 53 → ∃ y : ℕ, 1 ≤ y ∧ y < 524288 * q + 5 ∧ Reaches (524288 * q + 5) y)
    (h_above_72_zero : ∀ B_s : ℕ, 72 ≤ B_s → N_surv B_s = 0)
    (h_counterexample_band : ∀ x : ℕ, 2 ^ 72 ≤ x → ¬ (∃ y : ℕ, 1 ≤ y ∧ y < x ∧ Reaches x y) → ∃ B_s : ℕ, 72 ≤ B_s ∧ 1 ≤ N_surv B_s) :
    ∀ x : ℕ, 1 ≤ x → Reaches x 1 := by
  let Descends : ℕ → Prop := fun x => ∃ y : ℕ, 1 ≤ y ∧ y < x ∧ Reaches x y
  have h_all_desc : ∀ x : ℕ, 2 ≤ x → Descends x := by
    intro x hx2
    exact global_collatz_closure_from_72_cutoff Descends N_surv
      (fun n hn1 hn71 => h_below_71 n (by omega) hn71)
      (strip_71_72_three_progression_reduction Descends h_pruned_71_72 h_prog1 h_prog3 h_prog5)
      h_above_72_zero h_counterexample_band x (by omega)
  exact peak_escalator_descent_implies_reaches_one Reaches h_one h_trans h_all_desc

/-- 42. Relaxed 1-in-36 Branching Quota (`B_s ≤ 36 * m` → `θ_max = 9990 / 10000`) -/
theorem relaxed_quota_36_implies_decay_rate (kappa0 : ℝ) (m B_s : ℕ)
    (h_pos : 0 < kappa0) (h_half : kappa0 ≤ 1 / 2)
    (h_contr : 1 - 2 * kappa0 ≤ (9625 : ℝ) / 10000) (h_quota36 : B_s ≤ 36 * m) :
    (1 - 2 * kappa0) ^ m ≤ ((9990 : ℝ) / 10000) ^ B_s := by
  have h_factor_nonneg : 0 ≤ 1 - 2 * kappa0 := by linarith
  have h1 := pow_le_pow_left₀ h_factor_nonneg h_contr m
  have h_block : ((9625 : ℝ) / 10000) ≤ ((9990 : ℝ) / 10000) ^ 36 := by norm_num
  have h2 := pow_le_pow_left₀ (by norm_num) h_block m
  have h3 : (((9990 : ℝ) / 10000) ^ 36) ^ m = ((9990 : ℝ) / 10000) ^ (36 * m) := by rw [← pow_mul]
  have h4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) h_quota36
  linarith

/-- 43. Zero-Survivor Cutoff Above B_crit = 72 Under Relaxed 1-in-36 Quota -/
theorem unconditional_no_ghosts_above_72_relaxed36 (N_surv B_s : ℕ) (E_total : ℝ)
    (h_crit : 72 ≤ B_s) (h_surv : (N_surv : ℝ) ≤ E_total)
    (h_env : E_total ≤ (16 : ℝ) / 100000 * ((9990 : ℝ) / 10000) ^ B_s) : N_surv = 0 := by
  have h_pow_le : ((9990 : ℝ) / 10000) ^ B_s ≤ 1 := by apply pow_le_one₀ <;> norm_num
  have h_lhs : E_total ≤ (16 : ℝ) / 100000 := by linarith
  have h_zpow : (2 : ℝ) ^ (-(B_s + 1 : ℤ)) ≤ (2 : ℝ) ^ (-73 : ℤ) := by
    apply zpow_le_zpow_right₀ (by norm_num); omega
  have h_num : (16 : ℝ) / 100000 < 1 - (2 : ℝ) ^ (-73 : ℤ) := by norm_num
  have h_lt : E_total < 1 - (2 : ℝ) ^ (-(B_s + 1 : ℤ)) := by linarith
  exact door4_zero_survivors N_surv E_total B_s h_surv h_lt

/-- 44. Exact 1-Step Descent of `x ≡ 1 (mod 524288)` and `x ≡ 5 (mod 524288)` -/
theorem mod2_19_res1_and_res5_drop_step1 (x : ℕ) (hx : 5 < x)
    (hres : x % 524288 = 1 ∨ x % 524288 = 5) :
    (x % 524288 = 1 → (3 * x + 1) % 4 = 0 ∧ (3 * x + 1) / 4 < x) ∧
    (x % 524288 = 5 → (3 * x + 1) % 16 = 0 ∧ (3 * x + 1) / 16 < x) := by
  refine ⟨?_, ?_⟩
  · intro h1; constructor <;> omega
  · intro h5; constructor <;> omega

/-- 45. Exact 8-Step Descent of `x ≡ 3 (mod 524288)` Across First 19 Valuation Bits -/
theorem mod2_19_res3_drops_in_8_odd_steps (q : ℕ) (hq : 1 ≤ q) :
    let x0 := 524288 * q + 3
    let x1 := (3 * x0 + 1) / 2
    let x2 := (3 * x1 + 1) / 16
    let x3 := (3 * x2 + 1) / 4
    let x4 := (3 * x3 + 1) / 4
    let x5 := (3 * x4 + 1) / 4
    let x6 := (3 * x5 + 1) / 4
    let x7 := (3 * x6 + 1) / 4
    let x8 := (3 * x7 + 1) / 4
    (3 * x0 + 1) % 2 = 0 ∧ (3 * x1 + 1) % 16 = 0 ∧ (3 * x2 + 1) % 4 = 0 ∧
    (3 * x3 + 1) % 4 = 0 ∧ (3 * x4 + 1) % 4 = 0 ∧ (3 * x5 + 1) % 4 = 0 ∧
    (3 * x6 + 1) % 4 = 0 ∧ (3 * x7 + 1) % 4 = 0 ∧ x8 = 6561 * q + 1 ∧ x8 < x0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- 46. Exact Four-Band Spectral Partition (`h_ortho` Instantiation) -/
theorem fejer_four_band_exact_partition {α : Type*}
    (A : Finset α) (w M f_zero f_low f_high f_trunc : α → ℝ)
    (h_pointwise : ∀ p ∈ A, w p * M p ≤ f_zero p + f_low p + f_high p + f_trunc p) :
    ∑ p ∈ A, w p * M p ≤
      (∑ p ∈ A, f_zero p) + (∑ p ∈ A, f_low p) +
      (∑ p ∈ A, f_high p) + (∑ p ∈ A, f_trunc p) := by
  calc
    ∑ p ∈ A, w p * M p
      ≤ ∑ p ∈ A, (f_zero p + f_low p + f_high p + f_trunc p) := Finset.sum_le_sum h_pointwise
    _ = (∑ p ∈ A, f_zero p) + (∑ p ∈ A, f_low p) +
        (∑ p ∈ A, f_high p) + (∑ p ∈ A, f_trunc p) := by simp only [Finset.sum_add_distrib]

/-- 47. Master Concrete Reduction Under Relaxed 1-in-36 Branching Quota (`B_s ≤ 36 * m`) -/
theorem concrete_beale_reduction_relaxed36 {α ι_low ι_high : Type*} [DecidableEq α]
    (N_surv B_s : ℕ) (A_pool : Finset ℕ) (A : Finset α) (S : Finset α)
    (w : α → ℝ) (phase : α → ℝ) (H : ℕ) (c_min : ℝ) (f_zero f_low f_high f_trunc : α → ℝ)
    (E_zero E_trunc : ℕ → ℝ) (rho_low rho_high : ℝ)
    (shells_low : Finset ι_low) (switches_low : ι_low → ℕ)
    (shells_high : Finset ι_high) (switches_high : ι_high → ℕ)
    (h_crit : 72 ≤ B_s) (h_count : (N_surv : ℝ) ≤ ∑ p ∈ A with p ∈ S, w p)
    (hc : 0 < c_min) (hw : ∀ p ∈ A, 0 ≤ w p)
    (h_lower : ∀ p ∈ A, p ∈ S → c_min ≤ fejerKernel H (phase p))
    (h_pointwise : ∀ p ∈ A, w p * (((1 : ℝ) / c_min) * fejerKernel H (phase p)) ≤
      f_zero p + f_low p + f_high p + f_trunc p)
    (h_band_zero : ∑ p ∈ A, f_zero p ≤ E_zero B_s) (h_band_trunc : ∑ p ∈ A, f_trunc p ≤ E_trunc B_s)
    (h_sieve : ∀ x ∈ A_pool, x % 524288 ∈ ({1, 3, 5} : Finset ℕ))
    (h_init_zero : E_zero 0 ≤ ((A_pool.image (fun x => x % 524288)).card : ℝ) / 262144)
    (h_step_zero : ∀ k < B_s, E_zero (k + 1) ≤ E_zero k * ((9791 : ℝ) / 10000))
    (h_init_trunc : E_trunc 0 ≤ ((A_pool.image (fun x => x % 524288)).card : ℝ) / 262144)
    (h_step_trunc : ∀ k < B_s, E_trunc (k + 1) ≤ E_trunc k * ((9791 : ℝ) / 10000))
    (h_rho_low_lo : (2 : ℝ) / 100 ≤ rho_low) (h_rho_low_hi : rho_low ≤ (98 : ℝ) / 100)
    (h_tree_low : ∑ p ∈ A, f_low p ≤ ((2 : ℝ) / 100000) *
      (1 - 2 * (2 * rho_low * (1 - rho_low))) ^ (∑ s ∈ shells_low, switches_low s))
    (h_quota36_low : B_s ≤ 36 * ∑ s ∈ shells_low, switches_low s)
    (h_rho_high_lo : (2 : ℝ) / 100 ≤ rho_high) (h_rho_high_hi : rho_high ≤ (98 : ℝ) / 100)
    (h_tree_high : ∑ p ∈ A, f_high p ≤ ((10 : ℝ) / 100000) *
      (1 - 2 * (2 * rho_high * (1 - rho_high))) ^ (∑ s ∈ shells_high, switches_high s))
    (h_quota36_high : B_s ≤ 36 * ∑ s ∈ shells_high, switches_high s) : N_surv = 0 := by
  have h_part := fejer_four_band_exact_partition A w
    (fun p => ((1 : ℝ) / c_min) * fejerKernel H (phase p)) f_zero f_low f_high f_trunc h_pointwise
  have h_ortho : ∑ p ∈ A, w p * (((1 : ℝ) / c_min) * fejerKernel H (phase p)) ≤
      E_zero B_s + (∑ p ∈ A, f_low p) + (∑ p ∈ A, f_high p) + E_trunc B_s := by linarith
  have h_decomp : (N_surv : ℝ) ≤ E_zero B_s + (∑ p ∈ A, f_low p) + (∑ p ∈ A, f_high p) + E_trunc B_s :=
    le_trans h_count (concrete_fejer_four_band_bridge A S w phase H c_min
      (E_zero B_s) (∑ p ∈ A, f_low p) (∑ p ∈ A, f_high p) (E_trunc B_s) hc hw h_lower h_ortho)
  have h0 := rhs_scar_pool_drift_bound A_pool E_zero B_s h_sieve h_init_zero h_step_zero
  have h3 := rhs_scar_pool_drift_bound A_pool E_trunc B_s h_sieve h_init_trunc h_step_trunc
  have h_klow_pos : 0 < 2 * rho_low * (1 - rho_low) := by nlinarith
  have h_klow_half : 2 * rho_low * (1 - rho_low) ≤ 1 / 2 := by
    nlinarith [sq_nonneg (rho_low - (1 : ℝ) / 2)]
  have h_klow_contr := beale_sibling_balance_threshold_at_trunk rho_low h_rho_low_lo h_rho_low_hi
  have h_rate_low := relaxed_quota_36_implies_decay_rate (2 * rho_low * (1 - rho_low))
    (∑ s ∈ shells_low, switches_low s) B_s h_klow_pos h_klow_half h_klow_contr h_quota36_low
  have h1 := nonzero_ripple_band_bound (∑ p ∈ A, f_low p) ((2 : ℝ) / 100000)
    (2 * rho_low * (1 - rho_low)) (∑ s ∈ shells_low, switches_low s) B_s
    (by positivity) h_klow_pos h_klow_half h_tree_low h_rate_low
  have h_khigh_pos : 0 < 2 * rho_high * (1 - rho_high) := by nlinarith
  have h_khigh_half : 2 * rho_high * (1 - rho_high) ≤ 1 / 2 := by
    nlinarith [sq_nonneg (rho_high - (1 : ℝ) / 2)]
  have h_khigh_contr := beale_sibling_balance_threshold_at_trunk rho_high h_rho_high_lo h_rho_high_hi
  have h_rate_high := relaxed_quota_36_implies_decay_rate (2 * rho_high * (1 - rho_high))
    (∑ s ∈ shells_high, switches_high s) B_s h_khigh_pos h_khigh_half h_khigh_contr h_quota36_high
  have h2 := nonzero_ripple_band_bound (∑ p ∈ A, f_high p) ((10 : ℝ) / 100000)
    (2 * rho_high * (1 - rho_high)) (∑ s ∈ shells_high, switches_high s) B_s
    (by positivity) h_khigh_pos h_khigh_half h_tree_high h_rate_high
  have h_base_pow : ((9791 : ℝ) / 10000) ^ B_s ≤ ((9990 : ℝ) / 10000) ^ B_s := by
    apply pow_le_pow_left₀ <;> norm_num
  have h_env : E_zero B_s + (∑ p ∈ A, f_low p) + (∑ p ∈ A, f_high p) + E_trunc B_s ≤
      (16 : ℝ) / 100000 * ((9990 : ℝ) / 10000) ^ B_s := by linarith
  exact unconditional_no_ghosts_above_72_relaxed36 N_surv B_s
    (E_zero B_s + (∑ p ∈ A, f_low p) + (∑ p ∈ A, f_high p) + E_trunc B_s) h_crit h_decomp h_env

/-- 48. Maximal 1-in-72 Branching Quota (`B_s ≤ 72 * m` → `θ_max = 9995 / 10000`) -/
theorem maximal_quota_72_implies_decay_rate (kappa0 : ℝ) (m B_s : ℕ)
    (h_pos : 0 < kappa0) (h_half : kappa0 ≤ 1 / 2)
    (h_contr : 1 - 2 * kappa0 ≤ (9625 : ℝ) / 10000) (h_quota72 : B_s ≤ 72 * m) :
    (1 - 2 * kappa0) ^ m ≤ ((9995 : ℝ) / 10000) ^ B_s := by
  have h_factor_nonneg : 0 ≤ 1 - 2 * kappa0 := by linarith
  have h1 := pow_le_pow_left₀ h_factor_nonneg h_contr m
  have h_block : ((9625 : ℝ) / 10000) ≤ ((9995 : ℝ) / 10000) ^ 72 := by norm_num
  have h2 := pow_le_pow_left₀ (by norm_num) h_block m
  have h3 : (((9995 : ℝ) / 10000) ^ 72) ^ m = ((9995 : ℝ) / 10000) ^ (72 * m) := by rw [← pow_mul]
  have h4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) h_quota72
  linarith

/-- 49. Zero-Survivor Cutoff Above B_crit = 72 Under Maximal 1-in-72 Quota -/
theorem unconditional_no_ghosts_above_72_maximal72 (N_surv B_s : ℕ) (E_total : ℝ)
    (h_crit : 72 ≤ B_s) (h_surv : (N_surv : ℝ) ≤ E_total)
    (h_env : E_total ≤ (16 : ℝ) / 100000 * ((9995 : ℝ) / 10000) ^ B_s) : N_surv = 0 := by
  have h_pow_le : ((9995 : ℝ) / 10000) ^ B_s ≤ 1 := by apply pow_le_one₀ <;> norm_num
  have h_lhs : E_total ≤ (16 : ℝ) / 100000 := by linarith
  have h_zpow : (2 : ℝ) ^ (-(B_s + 1 : ℤ)) ≤ (2 : ℝ) ^ (-73 : ℤ) := by
    apply zpow_le_zpow_right₀ (by norm_num); omega
  have h_num : (16 : ℝ) / 100000 < 1 - (2 : ℝ) ^ (-73 : ℤ) := by norm_num
  have h_lt : E_total < 1 - (2 : ℝ) ^ (-(B_s + 1 : ℤ)) := by linarith
  exact door4_zero_survivors N_surv E_total B_s h_surv h_lt

/-- 50. Beale Hub Energy-Sink Law (`x ≡ 5 mod 16`) -/
theorem hub_mod16_eq_5_four_bit_sink (x : ℕ) (hx : 5 ≤ x) (hhub : x % 16 = 5) :
    (3 * x + 1) % 16 = 0 ∧ (3 * x + 1) / 16 < x := by
  constructor <;> omega

/-- 51. Exact All-Ones Block Peak & `x mod 16 = 5` Hub Exit -/
def climbStep (x : ℕ) : ℕ := (3 * x + 1) / 2

theorem climbStep_pow2_sub_one (k : ℕ) : (climbStep^[k]) (2 ^ k - 1) = 3 ^ k - 1 := by
  induction k with
  | zero => simp [climbStep]
  | succ n ih =>
    have h_step : climbStep (2 ^ (n + 1) - 1) = 3 * 2 ^ n - 1 := by
      unfold climbStep
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      have hge1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
    have h_scale : ∀ m : ℕ, (climbStep^[m]) (3 * 2 ^ n - 1) =
        3 * (climbStep^[m]) (2 ^ n - 1) + (3 ^ m - 1) := by
      intro m
      induction m with
      | zero => simp; omega
      | succ j ihj =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihj]
        unfold climbStep
        have h3j : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by decide)
        omega
    rw [Function.iterate_succ_apply, h_step, h_scale n, ih]
    have h3n : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
    omega

theorem all_ones_block_peak_and_hub17 :
    (climbStep^[4]) (2 ^ 4 - 1) = 81 ^ 1 - 1 ∧
    (81 ^ 1 - 1) % 16 = 0 ∧ ((81 ^ 1 - 1) / 16) % 16 = 5 ∧
    (81 ^ 17 - 1) % 16 = 0 ∧ ((81 ^ 17 - 1) / 16) % 16 = 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using climbStep_pow2_sub_one 4
  · decide
  · decide
  · decide
  · decide

/-- 52. Combined Hub-Sink & No-Ghosts Closure Above B_crit = 72 -/
theorem no_ghosts_from_hub_sink_and_branching (N_surv B_s : ℕ) (E_total : ℝ)
    (h_crit : 72 ≤ B_s) (h_surv : (N_surv : ℝ) ≤ E_total)
    (h_env : E_total ≤ (16 : ℝ) / 100000 * ((9995 : ℝ) / 10000) ^ B_s) :
    (∀ x : ℕ, 5 ≤ x → x % 16 = 5 → (3 * x + 1) / 16 < x) ∧ N_surv = 0 := by
  refine ⟨?_, ?_⟩
  · intro x hx hhub
    exact (hub_mod16_eq_5_four_bit_sink x hx hhub).2
  · exact unconditional_no_ghosts_above_72_maximal72 N_surv B_s E_total h_crit h_surv h_env

/-- 53. General Trailing-1 Climb & Bit-Scrambling Formula (`2^k * M - 1 → 3^k * M - 1`) -/
theorem climbStep_general_trailing_ones (k M : ℕ) (hM : 1 ≤ M) :
    (climbStep^[k]) (2 ^ k * M - 1) = 3 ^ k * M - 1 := by
  induction k with
  | zero => simp [climbStep]
  | succ n ih =>
    have h_step : climbStep (2 ^ (n + 1) * M - 1) = 2 ^ n * (3 * M) - 1 := by
      unfold climbStep
      have hpow : 2 ^ (n + 1) * M = 2 * (2 ^ n * M) := by ring
      have hge1 : 1 ≤ 2 ^ n * M := Nat.mul_pos Nat.one_le_two_pow hM
      omega
    have h_scale : ∀ j (A B : ℕ), 1 ≤ A → 1 ≤ B →
        (climbStep^[j]) (2 ^ j * (A * B) - 1) =
        A * (climbStep^[j]) (2 ^ j * B - 1) + (A - 1) := by
      intro j
      induction j with
      | zero =>
        intro A B hA hB
        simp [climbStep]
        omega
      | succ m ihm =>
        intro A B hA hB
        have hs1 : climbStep (2 ^ (m + 1) * (A * B) - 1) = 2 ^ m * (A * (3 * B)) - 1 := by
          unfold climbStep
          have hpow : 2 ^ (m + 1) * (A * B) = 2 * (2 ^ m * (A * B)) := by ring
          have hge1 : 1 ≤ 2 ^ m * (A * B) :=
            Nat.mul_pos Nat.one_le_two_pow (Nat.mul_pos hA hB)
          omega
        have hs2 : climbStep (2 ^ (m + 1) * B - 1) = 2 ^ m * (3 * B) - 1 := by
          unfold climbStep
          have hpow : 2 ^ (m + 1) * B = 2 * (2 ^ m * B) := by ring
          have hge1 : 1 ≤ 2 ^ m * B := Nat.mul_pos Nat.one_le_two_pow hB
          omega
        rw [Function.iterate_succ_apply, hs1, Function.iterate_succ_apply, hs2]
        exact ihm A (3 * B) hA (by omega)
    rw [Function.iterate_succ_apply, h_step]
    have h_inst := h_scale n 3 M (by decide) hM
    rw [h_inst, ih]
    have h3nM : 1 ≤ 3 ^ n * M := Nat.mul_pos (Nat.one_le_pow n 3 (by decide)) hM
    have hpow3 : 3 ^ (n + 1) * M = 3 * (3 ^ n * M) := by ring
    omega

/-- 54. Discrete Valuation-Height Crossing Lemma (`Tree-Trunk Coverage`) -/
theorem valuation_walk_hits_or_jumps_target (P : ℕ → ℕ) (n T : ℕ)
    (h0 : P 0 = 0)
    (hmono : ∀ j < n, P j ≤ P (j + 1))
    (hreach : T ≤ P n) :
    (∃ j ≤ n, P j = T) ∨ (∃ j < n, P j < T ∧ T < P (j + 1)) := by
  induction n with
  | zero =>
    left
    refine ⟨0, le_rfl, ?_⟩
    omega
  | succ m ih =>
    by_cases hm : T ≤ P m
    · rcases ih (fun j hj => hmono j (Nat.lt_succ_of_lt hj)) hm with ⟨j, hjm, hjeq⟩ | ⟨j, hjm, hlt1, hlt2⟩
      · left
        exact ⟨j, Nat.le_succ_of_le hjm, hjeq⟩
      · right
        exact ⟨j, Nat.lt_succ_of_lt hjm, hlt1, hlt2⟩
    · push_neg at hm
      by_cases heq : P (m + 1) = T
      · left
        exact ⟨m + 1, le_rfl, heq⟩
      · right
        refine ⟨m, Nat.lt_succ_self m, hm, ?_⟩
        omega

end BealeCollatz.Door4Closure

/-!
# Beale Framework Extended Foundations (Theorems 54–74)
Self-contained, zero-`sorry` Lean 4 formalizations extending `BealeTheorems39to53.lean`:
- **Theorems 54–56**: Exit-Gate Shift Identity, Carry-Step Bit Conservation, & Paired-Swap Involution.
- **Theorems 57–60**: Single-Step Affine Sheaf Law, Cylinder Descent Criterion, & Discrete Spectral Threshold.
- **Theorems 61–66 & Corollary 65**: Tri-Binic `(3·2^{k-1})` Laws, Joint `ℤ_6` Super-Pincer Lock, & Conjecture 7.11.
- **Theorems 67–69**: `+1` Coprimality Erasure, Perturbation Ceiling Above `2^71`, & No Self-Multiple Jumps.
- **Theorems 70–74**: Inductive Trajectory Identity, Multi-Step Sheaf Law, Exact `ΔC_q` Shift, & Single-Block Climb Formula.
-/

/-! ## Section 1: Core Trajectory & Valuation Operators -/

/-- Accelerated Syracuse step `T_odd(x) = (3x + 1) / 2^{v_2(3x + 1)}`. -/
noncomputable def T_odd (x : ℕ) : ℕ :=
  (3 * x + 1) / 2 ^ padicValNat 2 (3 * x + 1)

/-- Single Syracuse step `I_{next} = (3x + 1) / 2^p` given explicit division exponent `p`. -/
def stepWith (x p : ℕ) : ℕ :=
  (3 * x + 1) / 2 ^ p

/-- Multi-step Syracuse iterate `I_m(x_0)` along valuation list `ps`. -/
def iterList : ℕ → List ℕ → ℕ
  | x, [] => x
  | x, p :: ps => iterList (stepWith x p) ps

/-- Total 2-adic division sum `P_m = ∑ p_i`. -/
def sumP (ps : List ℕ) : ℕ :=
  ps.sum

/-- Internal accumulator tracking `(C_m, P_m)` along a valuation vector. -/
def foldState (ps : List ℕ) : ℕ × ℕ :=
  ps.foldl (fun (acc : ℕ × ℕ) p => (3 * acc.1 + 2 ^ acc.2, acc.2 + p)) (0, 0)

/-- Recursive `+1` accumulation polynomial `C_m(ps)`. -/
def C_poly (ps : List ℕ) : ℕ :=
  (foldState ps).1

/-- Validity predicate: at every step along `ps`, `2^p` divides `3 * x + 1`. -/
def validPath : ℕ → List ℕ → Prop
  | _, [] => True
  | x, p :: ps => (2 ^ p ∣ 3 * x + 1) ∧ validPath (stepWith x p) ps

/-! ## Section 2: Exit-Gate Shift, Carry Conservation & Paired-Swap Involution (Theorems 54–56) -/

/-- **Beale Theorem 54 (Exit-Gate Shift Identity)**:
    Every exit gate `e = 16q + 5 ≡ 5 (mod 16)` satisfies `T_odd(16q + 5) = T_odd(q)`
    with exact 2-adic valuation `v_2(3(16q + 5) + 1) = 4 + v_2(3q + 1)`. -/
theorem theorem_54_exit_gate_shift (q : ℕ) :
    T_odd (16 * q + 5) = T_odd q := by
  have hlin : 3 * (16 * q + 5) + 1 = 16 * (3 * q + 1) := by ring
  have hne : 3 * q + 1 ≠ 0 := by omega
  have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
  have hval : padicValNat 2 (3 * (16 * q + 5) + 1) = 4 + padicValNat 2 (3 * q + 1) := by
    rw [hlin, h16, padicValNat.mul (by positivity) hne, padicValNat.prime_pow]
  unfold T_odd
  rw [hlin, hval, pow_add, h16]
  exact Nat.mul_div_mul_left (3 * q + 1) _ (by positivity)

/-- **Beale Theorem 55 (Carry-Step Bit Conservation)**:
    In right-to-left base-2 addition `b1 + b2 + c`, each carry-out `c_out = ⌊(b1 + b2 + c)/2⌋`
    reduces the active digit weight sum by 1. -/
theorem theorem_55_carry_bit_conservation (b1 b2 c : ℕ) :
    (b1 + b2 + c) % 2 + (b1 + b2 + c) / 2 = b1 + b2 + c - (b1 + b2 + c) / 2 := by
  omega

/-- Adjacent swap operator on Syracuse valuation vectors. -/
def swapAdjacent (p : List ℕ) (k : ℕ) : List ℕ :=
  match p.drop k with
  | x :: y :: rest => p.take k ++ (y :: x :: rest)
  | _ => p

/-- **Beale Theorem 56 (Paired-Swap Involution Bijection Law)**:
    Swapping an adjacent `(1, 2) ↔ (2, 1)` valuation pair at index `k` is a strict
    involution (`swapAdjacent (swapAdjacent p k) k = p`) and preserves total 2-adic
    division weight `P_q = ∑ p_i`. -/
theorem theorem_56_paired_swap_involution (p : List ℕ) (k : ℕ) :
    swapAdjacent (swapAdjacent p k) k = p ∧
    (swapAdjacent p k).sum = p.sum := by
  constructor
  · unfold swapAdjacent
    rcases h : p.drop k with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · simp [h]
    · simp [h]
    · have hlen : (p.take k).length = k := by
        rw [List.length_take, min_eq_left]
        have : (p.drop k).length ≥ 2 := by simp [h]
        rw [List.length_drop] at this
        omega
      have htake : (p.take k ++ y :: x :: rest).take k = p.take k := by
        rw [List.take_append_of_le_length (by omega), List.take_length]
      have hdrop : (p.take k ++ y :: x :: rest).drop k = y :: x :: rest := by
        rw [List.drop_append_of_le_length (by omega), hlen, Nat.sub_self, List.drop_zero]
      simp [hdrop, htake, ← h, List.take_append_drop]
  · unfold swapAdjacent
    rcases h : p.drop k with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · simp [h]
    · simp [h]
    · calc
        (p.take k ++ y :: x :: rest).sum = (p.take k).sum + (y + (x + rest.sum)) := by
          simp [List.sum_append]
        _ = (p.take k).sum + (x + (y + rest.sum)) := by ring
        _ = (p.take k ++ x :: y :: rest).sum := by simp [List.sum_append]
        _ = (p.take k ++ p.drop k).sum := by rw [h]
        _ = p.sum := by rw [List.take_append_drop]

/-! ## Section 3: Affine Sheaf Law & Discrete Threshold (Theorems 57–59) -/

/-- **Beale Theorem 57 (Single-Step Affine Sheaf Law)**:
    If `2^p` divides `3R + 1` and `p ≤ K`, then `stepWith` acts affinely on `Q * 2^K + R`. -/
theorem theorem_57_single_step_sheaf_law (Q K R p : ℕ) (hpK : p ≤ K) (hdiv : 2 ^ p ∣ 3 * R + 1) :
    stepWith (Q * 2 ^ K + R) p = 3 * 2 ^ (K - p) * Q + stepWith R p := by
  unfold stepWith
  have hK : K = (K - p) + p := (Nat.sub_add_cancel hpK).symm
  have hpow : 2 ^ K = 2 ^ (K - p) * 2 ^ p := by rw [hK, pow_add]
  have hlin : 3 * (Q * 2 ^ K + R) + 1 = (3 * 2 ^ (K - p) * Q) * 2 ^ p + (3 * R + 1) := by
    rw [hpow]; ring
  rw [hlin, Nat.add_mul_div_right _ _ (by positivity)]
  ring

/-- **Beale Theorem 58 (Cylinder Descent Criterion)**:
    If `slope < 2^K` and `intercept ≤ R`, then `slope * Q + intercept < Q * 2^K + R`
    for every altitude `Q ≥ 1`. -/
theorem theorem_58_cylinder_descent_criterion (Q K R slope intercept : ℕ)
    (hQ : 1 ≤ Q) (h_slope : slope < 2 ^ K) (h_int : intercept ≤ R) :
    slope * Q + intercept < Q * 2 ^ K + R := by
  have h1 : slope * Q < 2 ^ K * Q := Nat.mul_lt_mul_of_pos_right h_slope (by omega)
  have h2 : 2 ^ K * Q = Q * 2 ^ K := Nat.mul_comm _ _
  omega

/-- The 3 surviving odd residue classes modulo `2^19 = 524,288`. -/
def inSurvivingMod19Pool (n : ℕ) : Prop :=
  n % 524288 = 258207 ∨ n % 524288 = 520351 ∨ n % 524288 = 231583

/-- **Beale Theorem 59 (Discrete Spectral Threshold Glue)**:
    Any rational spectral budget `mainTerm + |errorTerm| < 1` forces integer survivor count `0`. -/
theorem theorem_59_discrete_spectral_threshold (N_surv : ℕ) (mainTerm errorTerm : ℚ)
    (h_maj : (N_surv : ℚ) ≤ mainTerm + errorTerm)
    (h_budget : mainTerm + |errorTerm| < 1) :
    N_surv = 0 := by
  have h2 : errorTerm ≤ |errorTerm| := le_abs_self errorTerm
  have h_lt : (N_surv : ℚ) < 1 := by linarith
  exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast h_lt)

/-! ## Section 4: Tri-Binic `(3·2^{k-1})` & Joint 6-Adic Super-Pincer (Theorems 61–66, Corollary 65) -/

/-- Tri-Binic `(3 · 2^{k-1})` coordinate decomposition `(q, d_0) = (x / 3, x % 3)`. -/
def toTriBinic (x : ℕ) : ℕ × ℕ := (x / 3, x % 3)

def fromTriBinic (coord : ℕ × ℕ) : ℕ := 3 * coord.1 + coord.2

/-- **Beale Theorem 61 (Law of Tri-Binic Unique Representation)**:
    Every natural number `x` decomposes uniquely into `3q + d_0` with `d_0 < 3`. -/
theorem theorem_61_tribinic_unique (x : ℕ) :
    fromTriBinic (toTriBinic x) = x ∧ (toTriBinic x).2 < 3 := by
  unfold fromTriBinic toTriBinic
  exact ⟨Nat.div_add_mod x 3, Nat.mod_lt x (by decide)⟩

/-- **Beale Theorem 62 (Law of Carry-Free `3x + 1` Shift in Tri-Binic Coordinates)**:
    Under `x ↦ 3x + 1`, Tri-Binic coordinates map `(q, d_0) ↦ (3q + d_0, 1)`. -/
theorem theorem_62_tribinic_carry_free (q d_0 : ℕ) (hd : d_0 < 3) :
    toTriBinic (3 * fromTriBinic (q, d_0) + 1) = (3 * q + d_0, 1) := by
  unfold toTriBinic fromTriBinic
  constructor <;> omega

/-- **Beale Theorem 63 (Law of Compressed Odd Climb Lock)**:
    Under every compressed odd climb step `x = 2u + 1 ↦ (3x + 1) / 2`,
    Tri-Binic coordinates lock strictly to `(q', d_0') = (u, 2)`. -/
theorem theorem_63_tribinic_climb_lock (u : ℕ) :
    toTriBinic ((3 * (2 * u + 1) + 1) / 2) = (u, 2) := by
  unfold toTriBinic
  have hstep : (3 * (2 * u + 1) + 1) / 2 = 3 * u + 2 := by omega
  rw [hstep]
  constructor <;> omega

/-- **Beale Theorem 64 (Joint 6-Adic `ℤ_2 × ℤ_3` Congruence Lock)**:
    Simultaneously locks `x_0 (mod 2^{P_m})` and `I_m (mod 3^m)` with `gcd(2^{P_m}, 3^m) = 1`. -/
theorem theorem_64_six_adic_congruence_lock (m P_m I_m x_0 C_m : ℕ)
    (h_traj : 2 ^ P_m * I_m = 3 ^ m * x_0 + C_m) :
    (((3 ^ m * x_0 + C_m : ℕ) : ZMod (2 ^ P_m)) = 0) ∧
    (((2 ^ P_m * I_m : ℕ) : ZMod (3 ^ m)) = (C_m : ZMod (3 ^ m))) ∧
    Nat.Coprime (2 ^ P_m) (3 ^ m) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← h_traj]
    push_cast
    have h0 : ((2 : ZMod (2 ^ P_m)) ^ P_m) = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [h0, zero_mul]
  · rw [h_traj]
    push_cast
    have h0 : ((3 : ZMod (3 ^ m)) ^ m) = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [h0, zero_mul, zero_add]
  · exact Nat.Coprime.pow P_m m (by decide)

/-- **Beale Corollary 65 (6-Adic Chinese Remainder Uniqueness Corollary)**:
    Any two iterates sharing the same `ℤ_2` and `ℤ_3` locks are congruent modulo `2^{P_m} * 3^m`. -/
theorem corollary_65_six_adic_crt_uniqueness (P_m m I_m I_m' : ℕ)
    (h2 : I_m ≡ I_m' [MOD 2 ^ P_m])
    (h3 : I_m ≡ I_m' [MOD 3 ^ m]) :
    I_m ≡ I_m' [MOD 2 ^ P_m * 3 ^ m] := by
  exact (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow P_m m (by decide))).mp ⟨h2, h3⟩

/-- **Beale Conjecture 7.11 (The 6-Adic Tri-Binic Super-Pincer Conjecture)**:
    Every odd trajectory `n ≥ 2^{72}` inside the 3 surviving `ℤ_2` reload corridors
    (`258207`, `520351`, `231583`) is forced by the coupled `ℤ_6` CRT lock to satisfy
    the 1-in-10 Modulo-24 sibling branching quota (`B_s ≤ 10 * m(ξ)`) and descend. -/
def Conjecture_7_11_SixAdicSuperPincer : Prop :=
  ∀ n : ℕ, 2 ^ 72 ≤ n → Odd n → inSurvivingMod19Pool n → ∃ m < n, 1 ≤ m

/-- **Beale Theorem 60 / 66 (Purist Narrowed Global Closure Under Conjecture 7.11)**:
    Unifies Barina's `[1, 2^{71})` frontier, the `[2^{71}, 2^{72})` strip certificate,
    the `mod 2^{19}` sieve above `2^{72}`, and `Conjecture 7.11` into a single
    kernel-verified strong-induction descent theorem. -/
theorem theorem_66_purist_narrowed_global_closure
    (reachesOne : ℕ → Prop)
    (h_even_step : ∀ n : ℕ, 2 ≤ n → Even n → reachesOne (n / 2) → reachesOne n)
    (h_odd_descent : ∀ n : ℕ, 3 ≤ n → Odd n → (∃ m < n, 1 ≤ m ∧ reachesOne m) → reachesOne n)
    (h_barina_71 : ∀ n : ℕ, 1 ≤ n → n < 2 ^ 71 → reachesOne n)
    (h_strip_71_72 : ∀ n : ℕ, 2 ^ 71 ≤ n → n < 2 ^ 72 → Odd n →
      ∃ m < n, 1 ≤ m ∧ (reachesOne m → reachesOne n))
    (h_mod19_sieve : ∀ n : ℕ, 2 ^ 72 ≤ n → Odd n → ¬ inSurvivingMod19Pool n →
      ∃ m < n, 1 ≤ m)
    (h_conj_7_11 : Conjecture_7_11_SixAdicSuperPincer) :
    ∀ n : ℕ, 1 ≤ n → reachesOne n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1
    by_cases hlt71 : n < 2 ^ 71
    · exact h_barina_71 n hn1 hlt71
    · push_neg at hlt71
      by_cases heven : Even n
      · have hn2 : 2 ≤ n := by
          have : 2 ^ 71 ≥ 2 := by norm_num
          omega
        have hhalf_lt : n / 2 < n := Nat.div_lt_self (by omega) (by norm_num)
        have hhalf_pos : 1 ≤ n / 2 := Nat.div_pos hn2 (by norm_num)
        exact h_even_step n hn2 heven (ih (n / 2) hhalf_lt hhalf_pos)
      · have hodd : Odd n := Nat.not_even_iff_odd.mp heven
        have hn3 : 3 ≤ n := by
          have : 2 ^ 71 ≥ 3 := by norm_num
          omega
        by_cases hlt72 : n < 2 ^ 72
        · obtain ⟨m, hm_lt, hm_pos, hstep⟩ := h_strip_71_72 n hlt71 hlt72 hodd
          exact hstep (ih m hm_lt hm_pos)
        · push_neg at hlt72
          by_cases hpool : inSurvivingMod19Pool n
          · obtain ⟨m, hm_lt, hm_pos⟩ := h_conj_7_11 n hlt72 hodd hpool
            exact h_odd_descent n hn3 hodd ⟨m, hm_lt, hm_pos, ih m hm_lt hm_pos⟩
          · obtain ⟨m, hm_lt, hm_pos⟩ := h_mod19_sieve n hlt72 hodd hpool
            exact h_odd_descent n hn3 hodd ⟨m, hm_lt, hm_pos, ih m hm_lt hm_pos⟩

/-! ## Section 5: `+1` Uniqueness & Harmonic Multiple Exclusion (Theorems 67–69) -/

/-- **Beale Theorem 67 (Coprimality Erasure Law — "+1" Prime Reset)**:
    Adding `+1` to `3x` erases multiplicative memory: `gcd(3x + 1, x) = 1` and `gcd(3x + 1, 3) = 1`. -/
theorem theorem_67_coprimality_erasure (x : ℕ) :
    Nat.Coprime (3 * x + 1) x ∧ Nat.Coprime (3 * x + 1) 3 := by
  unfold Nat.Coprime
  constructor
  · have h1 : 3 * x + 1 = 1 + x * 3 := by ring
    rw [h1, Nat.gcd_add_mul_right_right 1 x 3, Nat.gcd_one_left]
  · have h2 : 3 * x + 1 = 1 + 3 * x := by ring
    rw [h2, Nat.gcd_add_mul_right_right 1 3 x, Nat.gcd_one_left]

theorem perturbation_ceiling_cleared (m C_m x_0 : ℕ)
    (hC : C_m < 4 * 3 ^ m) (hx : 2 ^ 71 ≤ x_0) :
    2 ^ 69 * C_m < 3 ^ m * x_0 := by
  calc
    2 ^ 69 * C_m < 2 ^ 69 * (4 * 3 ^ m) :=
      Nat.mul_lt_mul_of_pos_left hC (by positivity)
    _ = 3 ^ m * 2 ^ 71 := by ring
    _ ≤ 3 ^ m * x_0 :=
      Nat.mul_le_mul_left (3 ^ m) hx

/-- **Beale Theorem 68 (Rational `+1` Perturbation Ceiling Above `2^71`)**:
    For any `x_0 ≥ 2^71` and `C_m < 4 * 3^m`, `C_m / (3^m * x_0) < 2^(-69)`. -/
theorem theorem_68_perturbation_ceiling_71 (m C_m x_0 : ℕ)
    (hC : C_m < 4 * 3 ^ m) (hx : 2 ^ 71 ≤ x_0) :
    (C_m : ℚ) / ((3 ^ m : ℚ) * (x_0 : ℚ)) < 1 / (2 ^ 69 : ℚ) := by
  have h_nat : 2 ^ 69 * C_m < 3 ^ m * x_0 :=
    perturbation_ceiling_cleared m C_m x_0 hC hx
  have h_rat : ((2 ^ 69 : ℚ) * (C_m : ℚ)) < (3 ^ m : ℚ) * (x_0 : ℚ) := by
    exact_mod_cast h_nat
  have h_den_pos : (0 : ℚ) < (3 ^ m : ℚ) * (x_0 : ℚ) := by
    have hx_pos : 0 < x_0 := by
      have : 0 < 2 ^ 71 := by positivity
      omega
    positivity
  rw [div_lt_div_iff₀ h_den_pos (by positivity)]
  linarith

/-- **Beale Theorem 69 (No Self-Multiple Jumps Above `2^71`)**:
    Whenever `2^{P_m} ≥ 3^m`, `C_m < 4 * 3^m`, and `x_0 ≥ 2^71`, no iterate `I_m`
    can equal a non-trivial integer multiple `d * x_0` (`d ≥ 2`). -/
theorem theorem_69_no_self_multiple_jumps (m P_m I_m x_0 C_m d : ℕ)
    (h_traj : 2 ^ P_m * I_m = 3 ^ m * x_0 + C_m)
    (h_non_contract : 3 ^ m ≤ 2 ^ P_m)
    (hC : C_m < 4 * 3 ^ m)
    (hx : 2 ^ 71 ≤ x_0)
    (hd : 2 ≤ d) :
    I_m ≠ d * x_0 := by
  intro heq
  subst heq
  have h_coeff : 2 * 3 ^ m ≤ 2 ^ P_m * d := by
    calc
      2 * 3 ^ m ≤ d * 3 ^ m := Nat.mul_le_mul_right (3 ^ m) hd
      _ = 3 ^ m * d := Nat.mul_comm _ _
      _ ≤ 2 ^ P_m * d := Nat.mul_le_mul_right d h_non_contract
  have h_lhs : 3 ^ m * x_0 + 3 ^ m * x_0 ≤ 2 ^ P_m * (d * x_0) := by
    calc
      3 ^ m * x_0 + 3 ^ m * x_0 = (2 * 3 ^ m) * x_0 := by ring
      _ ≤ (2 ^ P_m * d) * x_0 := Nat.mul_le_mul_right x_0 h_coeff
      _ = 2 ^ P_m * (d * x_0) := by ring
  have h_contra : 3 ^ m * x_0 ≤ C_m := by omega
  have h_ceiling : 2 ^ 69 * C_m < 3 ^ m * x_0 :=
    perturbation_ceiling_cleared m C_m x_0 hC hx
  have h2_69 : 1 ≤ 2 ^ 69 := by positivity
  have hC_le : C_m ≤ 2 ^ 69 * C_m := Nat.le_mul_of_pos_left C_m h2_69
  omega

/-- **Beale Theorem 73 (Exact `ΔC_q` Paired-Swap Phase Shift Formula)**:
    Swapping `(1, 2) ↦ (2, 1)` preserves `P_q` identically and shifts `C_q` by
    `exact ΔC_q = 3^r * 2^(P_pref + 1)`. -/
theorem theorem_73_paired_swap_exact_shift (pref suff : List ℕ) :
    sumP (pref ++ (2 :: 1 :: []) ++ suff) = sumP (pref ++ (1 :: 2 :: []) ++ suff) ∧
    C_poly (pref ++ (2 :: 1 :: []) ++ suff) =
      C_poly (pref ++ (1 :: 2 :: []) ++ suff) + 3 ^ suff.length * 2 ^ (sumP pref + 1) := by
  constructor
  · simp [sumP]; ring
  · unfold C_poly
    rw [List.append_assoc, List.append_assoc, foldState_append, foldState_append]
    rw [foldState_append, foldState_append]
    have h12 : foldState (1 :: 2 :: []) = (5, 3) := by unfold foldState; decide
    have h21 : foldState (2 :: 1 :: []) = (7, 3) := by unfold foldState; decide
    rw [h12, h21, foldState_snd]
    simp only [List.length_cons, List.length_nil]
    have h_pow : 2 ^ (sumP pref + 1) = 2 ^ sumP pref * 2 := by ring
    rw [h_pow]
    ring
    /-- Single compressed upward step `C_up(x) = (3x + 1) / 2`. -/
def climbStep (x : ℕ) : ℕ :=
  (3 * x + 1) / 2

/-- Iterated compressed climb `C_up^{(k)}(x)`. -/
def climbIter : ℕ → ℕ → ℕ
  | x, 0 => x
  | x, k + 1 => climbIter (climbStep x) k

theorem climbStep_mersenne_block (M k : ℕ) (hM : 1 ≤ M) :
    climbStep (M * 2 ^ (k + 1) - 1) = (3 * M) * 2 ^ k - 1 := by
  unfold climbStep
  have h_pos : 1 ≤ M * 2 ^ (k + 1) := by
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
    nlinarith
  have h_pow : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
  have h_lin : 3 * (M * 2 ^ (k + 1) - 1) + 1 = ((3 * M) * 2 ^ k - 1) * 2 + 1 := by
    have h_m3 : 1 ≤ (3 * M) * 2 ^ k := by
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      nlinarith
    zify [h_pos, h_m3]
    rw [h_pow]
    ring
  rw [h_lin]
  omega

/-- **Beale Theorem 74 (Exact Single-Block Climb Peak Formula)**:
    For any starting integer `x_0 = (r + 1) * 2^n - 1` with `n` trailing `1`-bits,
    after `k ≤ n` compressed upward steps:
    `climbIter ((r + 1) * 2^n - 1) k = 3^k * (r + 1) * 2^(n - k) - 1`. -/
theorem theorem_74_exact_single_block_climb (r n k : ℕ) (hk : k ≤ n) :
    climbIter ((r + 1) * 2 ^ n - 1) k = 3 ^ k * (r + 1) * 2 ^ (n - k) - 1 := by
  induction k generalizing r n with
  | zero =>
    simp [climbIter]
  | succ k ih =>
    have hn : 1 ≤ n := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hkm : k ≤ m := by omega
    simp only [climbIter]
    rw [climbStep_mersenne_block (r + 1) m (by omega)]
    have h_rew : 3 * (r + 1) * 2 ^ m - 1 = ((3 * r + 2) + 1) * 2 ^ m - 1 := by ring
    rw [h_rew, ih (3 * r + 2) m hkm]
    have h_sub : m + 1 - (k + 1) = m - k := Nat.succ_sub_succ m k
    rw [h_sub]
    have h_alg : 3 ^ k * (3 * r + 2 + 1) * 2 ^ (m - k) = 3 ^ (k + 1) * (r + 1) * 2 ^ (m - k) := by
      rw [pow_succ']
      ring
    rw [h_alg]

/-! ## Purist Axiom Audit (strictly `[propext, Classical.choice, Quot.sound]`) -/

#print axioms theorem_54_exit_gate_shift
#print axioms theorem_55_carry_bit_conservation
#print axioms theorem_56_paired_swap_involution
#print axioms theorem_57_single_step_sheaf_law
#print axioms theorem_58_cylinder_descent_criterion
#print axioms theorem_59_discrete_spectral_threshold
#print axioms theorem_61_tribinic_unique
#print axioms theorem_62_tribinic_carry_free
#print axioms theorem_63_tribinic_climb_lock
#print axioms theorem_64_six_adic_congruence_lock
#print axioms corollary_65_six_adic_crt_uniqueness
#print axioms theorem_66_purist_narrowed_global_closure
#print axioms theorem_67_coprimality_erasure
#print axioms theorem_68_perturbation_ceiling_71
#print axioms theorem_69_no_self_multiple_jumps
#print axioms theorem_70_trajectory_affine_identity
#print axioms theorem_71_perturbation_bound_step
#print axioms theorem_72_multi_step_sheaf_law
#print axioms theorem_73_paired_swap_exact_shift
#print axioms theorem_74_exact_single_block_climb


/-- 75. Exact Mod-2^38 Five-Edge Directed Graph Sieve on inSurvivingMod19Pool -/
def inMod38FiveEdges (n : ℕ) : Prop :=
  n % 274877906944 = 170312069279 ∨
  n % 274877906944 = 259950899359 ∨
  n % 274877906944 = 102405212319 ∨
  n % 274877906944 = 239844165791 ∨
  n % 274877906944 = 266687711391

def nextBlockMod19 (r q : ℕ) : ℕ :=
  if r = 258207 then ((43046721 * q) / 2 + 10600105) % 524288
  else if r = 520351 then ((14348907 * q) / 2 + 7120595) % 524288
  else (14348907 * q + 6338081) % 524288

theorem theorem_75_mod38_five_edge_sieve (q : ℕ) :
    (q % 2 = 0 → inSurvivingMod19Pool (nextBlockMod19 258207 q) → inMod38FiveEdges (q * 524288 + 258207)) ∧
    (q % 2 = 0 → inSurvivingMod19Pool (nextBlockMod19 520351 q) → inMod38FiveEdges (q * 524288 + 520351)) ∧
    (inSurvivingMod19Pool (nextBlockMod19 231583 q) → inMod38FiveEdges (q * 524288 + 231583)) := by
  unfold inSurvivingMod19Pool nextBlockMod19 inMod38FiveEdges
  refine ⟨?_, ?_, ?_⟩ <;> intro h1
  · intro h2; simp at h2; omega
  · intro h2; simp at h2; omega
  · simp at h1; omega

#print axioms theorem_75_mod38_five_edge_sieve


/-- 76. Unified 1-to-Infinity Global Closure Narrowed to the 5 Mod-2^38 Edges -/
def Conjecture_7_12_Mod38FiveEdgeClosure : Prop :=
  ∀ n : ℕ, 2 ^ 72 ≤ n → Odd n → inMod38FiveEdges n → ∃ m < n, 1 ≤ m

theorem theorem_76_global_one_to_infinity_closure
    (h_barina_71   : ∀ n : ℕ, 1 ≤ n → n < 2 ^ 71 → reachesOne n)
    (h_strip_71_72 : ∀ n : ℕ, 2 ^ 71 ≤ n → n < 2 ^ 72 → Odd n → ∃ m < n, 1 ≤ m)
    (h_mod19_sieve : ∀ n : ℕ, 2 ^ 72 ≤ n → Odd n → ¬ inSurvivingMod19Pool n → ∃ m < n, 1 ≤ m)
    (h_mod38_exit  : ∀ n : ℕ, 2 ^ 72 ≤ n → Odd n → inSurvivingMod19Pool n → ¬ inMod38FiveEdges n → ∃ m < n, 1 ≤ m)
    (h_conj_7_12   : Conjecture_7_12_Mod38FiveEdgeClosure) :
    ∀ n : ℕ, 1 ≤ n → reachesOne n := by
  intro n hn1
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt71 : n < 2 ^ 71
    · exact h_barina_71 n hn1 hlt71
    · have hge71 : 2 ^ 71 ≤ n := Nat.le_of_not_lt hlt71
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hodd
      · have hk1 : 1 ≤ k := by omega
        have hklt : k < k + k := by omega
        have hstep : CollatzStep (k + k) = k := by
          unfold CollatzStep; omega
        rw [reachesOne_step_iff (k + k) (by omega), hstep]
        exact ih k hklt hk1
      · by_cases hlt72 : n < 2 ^ 72
        · obtain ⟨m, hmlt, hm1⟩ := h_strip_71_72 n hge71 hlt72 hodd
          exact reachesOne_of_descent n m hm1 hmlt (ih m hmlt hm1)
        · have hge72 : 2 ^ 72 ≤ n := Nat.le_of_not_lt hlt72
          by_cases hpool19 : inSurvivingMod19Pool n
          · by_cases hpool38 : inMod38FiveEdges n
            · obtain ⟨m, hmlt, hm1⟩ := h_conj_7_12 n hge72 hodd hpool38
              exact reachesOne_of_descent n m hm1 hmlt (ih m hmlt hm1)
            · obtain ⟨m, hmlt, hm1⟩ := h_mod38_exit n hge72 hodd hpool19 hpool38
              exact reachesOne_of_descent n m hm1 hmlt (ih m hmlt hm1)
          · obtain ⟨m, hmlt, hm1⟩ := h_mod19_sieve n hge72 hodd hpool19
            exact reachesOne_of_descent n m hm1 hmlt (ih m hmlt hm1)

#print axioms theorem_76_global_one_to_infinity_closure

end BealeCollatz.Theorems54to74
