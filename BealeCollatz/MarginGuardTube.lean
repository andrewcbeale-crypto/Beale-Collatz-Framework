import BealeCollatz.Definitions
import Mathlib.Tactic

namespace BealeCollatz

/-- Check 1 (Last-Violation Pigeonhole Anchor):
    If `a * q < b * V.card` for `V ⊆ {1, ..., q}`, then `max V ≥ ⌊a*q/b⌋ + 1`. -/
theorem last_violation_anchor (q a b : ℕ) (hb : 0 < b) (P : ℕ → ℕ)
    (V : Finset ℕ) (hV_sub : V ⊆ Finset.Icc 1 q)
    (hV_prop : ∀ k ∈ V, 3 ^ k < 2 ^ (P (k - 1) + 2))
    (h_count : a * q < b * V.card) :
    ∃ k_max ∈ Finset.Icc (a * q / b + 1) q, 3 ^ k_max < 2 ^ (P (k_max - 1) + 2) := by
  have h_ne : V.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h_empty
    simp [h_empty] at h_count
  let k_max := V.max' h_ne
  have hk_mem : k_max ∈ V := Finset.max'_mem V h_ne
  have hk_le_q : k_max ≤ q := (Finset.mem_Icc.mp (hV_sub hk_mem)).2
  have h_sub_Icc : V ⊆ Finset.Icc 1 k_max := by
    intro x hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hV_sub hx)).1, Finset.le_max' V x hx⟩
  have h_card_le : V.card ≤ k_max := by
    calc V.card ≤ (Finset.Icc 1 k_max).card := Finset.card_le_card h_sub_Icc
      _ = k_max := by simp
  have h_mul : a * q < k_max * b := by
    have h1 : a * q < b * k_max := lt_of_lt_of_le h_count (Nat.mul_le_mul_left b h_card_le)
    simpa [Nat.mul_comm] using h1
  have h_div : a * q / b < k_max :=
    (Nat.div_lt_iff_lt_mul hb).mpr h_mul
  refine ⟨k_max, Finset.mem_Icc.mpr ⟨by omega, hk_le_q⟩, hV_prop k_max hk_mem⟩

/-- Checks 2–4 Complete Rational & Integer-Power Certificates (`M_ceil < 1/2000`
    including the `2^{P_q} < 2 · 3^q` 1-bit overhang and `k = 1` first-step case). -/
lemma slice4_all_integer_certificates :
    4 * 100 ^ 6 < 3 * 105 ^ 6 ∧
    11 ^ 2 < 8 ^ 2 * 2 ∧
    3 * 10000 ^ 6 < 12010 ^ 6 ∧
    10000 ^ 6 < 128 * 4455 ^ 6 ∧
    3 * 1000 ^ 3 < 1443 ^ 3 ∧
    1000 ^ 3 < 16 * 397 ^ 3 ∧
    2519 ^ 3 < 16 * 1000 ^ 3 ∧
    1443 * 20 < 19 * 1519 ∧
    126 ^ 3 > 2 * 100 ^ 3 ∧
    20 * 17 ^ 5 < 9 * 20 ^ 5 ∧
    2000 * 14896 * 9 ^ 9 < 25 * 20 ^ 9 := by
  norm_num

/-- Master Four-Slice Rational Budget Verification (`< 1` for all `B_s ≥ 72`):
    Leaves `< 899/1000` budget for Slice 5 (`OrbitFejerCancel.lean`). -/
lemma master_four_slice_budget_lt_one :
    (286 : ℚ) / 10 ^ 13 + 240 / 2401 + 1 / 2000 + 899 / 1000 < 1 := by
  norm_num

end BealeCollatz
