import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BealeCollatz.SandboxExtensions

/-- Local Syracuse operator (replace with `BealeCollatz.T_odd` if already defined in `Definitions.lean`). -/
noncomputable def T_odd_ext (x : ℕ) : ℕ :=
  (3 * x + 1) / 2 ^ padicValNat 2 (3 * x + 1)

/-- **Beale Theorem 54 (Exit-Gate Shift Identity)**:
    Every exit gate `e = 16q + 5 ≡ 5 (mod 16)` satisfies `T_odd(16q + 5) = T_odd(q)`
    with exact 2-adic valuation `v_2(3(16q + 5) + 1) = 4 + v_2(3q + 1)`. -/
theorem theorem_54_exit_gate_shift (q : ℕ) :
    T_odd_ext (16 * q + 5) = T_odd_ext q := by
  have hlin : 3 * (16 * q + 5) + 1 = 16 * (3 * q + 1) := by ring
  have hne : 3 * q + 1 ≠ 0 := by omega
  have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
  have hval : padicValNat 2 (3 * (16 * q + 5) + 1) = 4 + padicValNat 2 (3 * q + 1) := by
    rw [hlin, h16, padicValNat.mul (by positivity) hne, padicValNat.prime_pow]
  unfold T_odd_ext
  rw [hlin, hval, pow_add, h16]
  exact Nat.mul_div_mul_left (3 * q + 1) _ (by positivity)

/-- **Beale Theorem 55 (Carry-Step Bit Conservation)**:
    In right-to-left base-2 addition `b1 + b2 + c`, each carry-out `c_out = ⌊(b1 + b2 + c)/2⌋`
    reduces the active digit weight sum by 1 (`y_j + c_out = b1 + b2 + c - c_out`). -/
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

-- Purist Axiom Checks (should report only [propext, Classical.choice, Quot.sound])
#print axioms theorem_54_exit_gate_shift
#print axioms theorem_55_carry_bit_conservation
#print axioms theorem_56_paired_swap_involution

end BealeCollatz.SandboxExtensions
