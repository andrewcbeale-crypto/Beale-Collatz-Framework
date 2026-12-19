import Mathlib.Data.Nat.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace BealeCollatz

/-- Standard Collatz step on natural numbers. -/
def collatzStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Iterate `collatzStep` `k` times. -/
def collatzIter : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => collatzStep (collatzIter k n)

/-- Global convergence predicate: trajectory reaches `1` in finite steps. -/
def ConvergesToOne (n : ℕ) : Prop :=
  ∃ k : ℕ, collatzIter k n = 1

/-- Non-trivial cycle predicate: periodic orbit of length `k > 0` avoiding `1`. -/
def IsNonTrivialCycle (n : ℕ) : Prop :=
  1 < n ∧ ∃ k : ℕ, 0 < k ∧ collatzIter k n = n ∧ ∀ j < k, collatzIter j n ≠ 1

/-- Exit Gate predicate (`x ≡ 5 (mod 16)`), triggering `v₂(3x + 1) ≥ 4`. -/
def IsExitGate (x : ℕ) : Prop :=
  x % 2 = 1 ∧ x % 16 = 5

/-- Root Chain (`3 → 5 → 1`). -/
def InRootChain (x : ℕ) : Prop :=
  x = 3 ∨ x = 5 ∨ x = 1

/-- Cumulative halving sum `P_k = ∑_{i=0}^{k-1} p i` for a parity sequence `p : ℕ → ℕ`. -/
def cumHalvings (p : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, p i

/-- Carry polynomial `C_q(p) = ∑_{i=0}^{q-1} 3^{q - 1 - i} * 2^{P_i}`. -/
def carryPoly (p : ℕ → ℕ) (q : ℕ) : ℕ :=
  ∑ i ∈ Finset.range q, 3 ^ (q - 1 - i) * 2 ^ (cumHalvings p i)

/-- Interior Margin Guard (`P_{k-1} ≤ k log₂ 3 - 2` written in exact integer powers):
    `2^{P_{k-1} + 2} ≤ 3^k`. -/
def SatisfiesMarginGuard (p : ℕ → ℕ) (k : ℕ) : Prop :=
  2 ^ (cumHalvings p (k - 1) + 2) ≤ 3 ^ k

/-- Transition Shell condition at scale `B_s` (`B_s ≤ P_q` and `2^{P_q - 1} < 3^q`,
    capped at horizon `20 * B_s`). -/
def InTransitionShell (B_s q P_q : ℕ) : Prop :=
  B_s ≤ P_q ∧ 2 ^ (P_q - 1) < 3 ^ q ∧ q ≤ 20 * B_s

/-- Structure bundling the certified survivor measure, smooth Modulo-8 majorant,
    and total discrepancy error at scale `B_s`. -/
structure ShellMeasureData where
  N_surv : ℕ → ℚ
  mu_majorant : ℕ → ℚ
  E_total : ℕ → ℚ
  h_decomp : ∀ B_s : ℕ, 72 ≤ B_s →
    N_surv B_s ≤ mu_majorant B_s + |E_total B_s|

/-- Hypothesis 4.4: The single remaining analytic condition closing `N_surv < 1`
    across the transition shell for every `B_s ≥ 72`. -/
def Hypothesis_4_4 (D : ShellMeasureData) : Prop :=
  ∀ B_s : ℕ, 72 ≤ B_s → D.mu_majorant B_s + |D.E_total B_s| < 1

end BealeCollatz
