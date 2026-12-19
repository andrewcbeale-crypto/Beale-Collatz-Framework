import Mathlib.Data.Nat.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace BealeCollatz.TrustedCore

/-- Classical Collatz map C : ℕ → ℕ. -/
def collatz (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else 3 * x + 1

/-- Iterated classical Collatz map C^(k)(x). -/
def collatzIter : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => collatzIter k (collatz x)

/-- 2-adic valuation ν₂(m) = max { r ≥ 0 : 2^r ∣ m }. -/
def nu2 (m : ℕ) : ℕ :=
  if m = 0 then 0 else padicValNat 2 m

/-- Accelerated odd Syracuse operator T_odd(x) = (3x + 1) / 2^(ν₂(3x + 1)). -/
def syracuseOdd (x : ℕ) : ℕ :=
  (3 * x + 1) / 2 ^ nu2 (3 * x + 1)

/-- Iterated odd Syracuse map I_m(x) = T_odd^(m)(x). -/
def syracuseIter : ℕ → ℕ → ℕ
  | 0, x => x
  | m + 1, x => syracuseIter m (syracuseOdd x)

/-- Conditional Beale Theorem #1 (Global Convergence). -/
def GlobalConvergenceStatement : Prop :=
  ∀ x : ℕ, 1 ≤ x → ∃ k : ℕ, collatzIter k x = 1

/-- Conditional Beale Theorem #2 (Uniqueness of Trivial Cycle). -/
def CycleUniquenessStatement : Prop :=
  ∀ x m : ℕ, 1 < x → 1 ≤ m → syracuseIter m x = x → False

end BealeCollatz.TrustedCore
