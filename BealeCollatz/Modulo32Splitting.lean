import BealeCollatz.Definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Omega

namespace BealeCollatz

/-- Lemma 4.3a (Modulo-32 Exit-Gate Splitting):
    Any odd integer `x ≡ 5 (mod 16)` partitions disjointly into `5 (mod 32)` (yielding `v₂ = 4`)
    and `21 (mod 32)` (yielding `v₂ ≥ 5` with reduced image `3q + 2`). -/
theorem exit_gate_five_bit_split (x : ℕ) (h_gate : IsExitGate x) :
    (x % 32 = 5 ∧ ∃ q : ℕ, x = 32 * q + 5 ∧ 3 * x + 1 = 2 ^ 4 * (6 * q + 1)) ∨
    (x % 32 = 21 ∧ ∃ q : ℕ, x = 32 * q + 21 ∧ 3 * x + 1 = 2 ^ 5 * (3 * q + 2)) := by
  have h16 : x % 16 = 5 := h_gate.2
  have h32 : x % 32 = 5 ∨ x % 32 = 21 := by omega
  rcases h32 with h5 | h21
  · left
    refine ⟨h5, x / 32, by omega, ?_⟩
    have hx : x = 32 * (x / 32) + 5 := by omega
    linarith
  · right
    refine ⟨h21, x / 32, by omega, ?_⟩
    have hx : x = 32 * (x / 32) + 21 := by omega
    linarith

/-- Interior Margin Guard (`2^{P_{k-1} + 2} ≤ 3^k`):
    Guarantees a 2-bit (`4×`) safety buffer against carry-ripple overflow. -/
lemma margin_guard_four_mul_le (p : ℕ → ℕ) (k : ℕ) (h_guard : SatisfiesMarginGuard p k) :
    4 * 2 ^ (cumHalvings p (k - 1)) ≤ 3 ^ k := by
  unfold SatisfiesMarginGuard at h_guard
  have h_pow : 2 ^ (cumHalvings p (k - 1) + 2) = 4 * 2 ^ (cumHalvings p (k - 1)) := by
    rw [pow_add]
    ring
  linarith

end BealeCollatz
