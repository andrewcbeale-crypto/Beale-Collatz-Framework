import BealeCollatz.Definitions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Omega

namespace BealeCollatz

/-- Exact integer floor certificates at `B_s = 72`. -/
lemma shell_floor_integer_certs :
    (3 : ℕ) ^ 44 < 2 ^ 70 ∧ (2 : ℕ) ^ 71 < 3 ^ 45 := by
  norm_num

/-- Step 1 (Transition-Shell Entry Floor):
    For every `B_s ≥ 72`, any trajectory in the transition shell (`B_s ≤ P_q` and
    `2^{P_q - 1} < 3^q`) must take at least `45` odd steps (`45 ≤ q`). -/
theorem transition_shell_q_ge_45 (B_s q P_q : ℕ) (hBs : 72 ≤ B_s)
    (h_shell : InTransitionShell B_s q P_q) : 45 ≤ q := by
  by_contra h_lt
  have hq : q ≤ 44 := Nat.le_of_not_le h_lt
  have h_P71 : 71 ≤ P_q - 1 := by
    have := h_shell.1
    omega
  have h1 : 3 ^ q ≤ 3 ^ 44 := Nat.pow_le_pow_right (by norm_num) hq
  have h2 : 2 ^ 70 ≤ 2 ^ (P_q - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 3 ^ 44 < 2 ^ 70 := shell_floor_integer_certs.1
  have h4 : 2 ^ (P_q - 1) < 3 ^ q := h_shell.2.1
  omega

/-- Lumped 3×3 greedy-motif transfer matrix `M_3(1, 1/5)` eigenvector verification
    `M_3 * (1, 4/5, 3/5)^T = (3/4) * (1, 4/5, 3/5)^T` and tail sum `< 1/10`. -/
lemma low_motif_rational_certificates :
    ((1 : ℚ) / 8) * 1 + (1 / 2) * (4 / 5) + (3 / 8) * (3 / 5) = (3 / 4) * 1 ∧
    ((1 : ℚ) / 5) * 1 + (1 / 2) * (4 / 5) + 0 * (3 / 5) = (3 / 4) * (4 / 5) ∧
    ((9 : ℚ) / 40) * 1 + 0 * (4 / 5) + (3 / 8) * (3 / 5) = (3 / 4) * (3 / 5) ∧
    (5 : ℚ) * (3 / 4) ^ 10 < 2 / 7 ∧
    (5 : ℚ) / 3 * (5 * (2 / 7) ^ 4 + 64 / 2401) = 240 / 2401 ∧
    (240 : ℚ) / 2401 < 1 / 10 := by
  norm_num

end BealeCollatz
