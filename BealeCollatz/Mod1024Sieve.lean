import Mathlib.Tactic

namespace BealeCollatz

/-- Bounded 2-adic valuation helper for kernel-computable `decide` checks:
    returns `(v, oddPart)` up to `fuel` powers of `2`. -/
def strip2Fuel : ℕ → ℕ → ℕ × ℕ
  | 0, n => (0, n)
  | fuel + 1, n =>
    if n % 2 = 0 then
      let res := strip2Fuel fuel (n / 2)
      (res.1 + 1, res.2)
    else
      (0, n)

/-- State for tracking exact affine Collatz trajectories modulo `2^10 = 1024`:
    `(rem, S, C, dropped)` where `2^S * x_m = 3^m * x_0 + C` and `rem = x_m mod 2^(10 - S)`. -/
structure SieveState where
  rem : ℕ
  S : ℕ
  C : ℕ
  dropped : Bool
  deriving DecidableEq, Repr

/-- Advance one accelerated Collatz odd step `m` (`1 ≤ m ≤ 6`) modulo `2^10 = 1024`. -/
def advanceSieveStep (m : ℕ) (st : SieveState) : SieveState :=
  if st.dropped then st
  else
    let res := strip2Fuel (10 - st.S) (3 * st.rem + 1)
    let v := res.1
    let S' := st.S + v
    let C' := 3 * st.C + 2 ^ st.S
    let rem' := ((3 * st.rem + 1) / 2 ^ v) % (2 ^ (10 - S'))
    let ok := decide (3 ^ m < 2 ^ S' ∧ C' < (2 ^ S' - 3 ^ m) * 1024)
    { rem := rem', S := S', C := C', dropped := ok }

/-- Run up to `6` accelerated odd steps on odd residue `r = 2 * k + 1` (`0 ≤ k < 512`). -/
def runMod1024Sieve (k : ℕ) : SieveState :=
  let r := 2 * k + 1
  let st0 : SieveState := { rem := r, S := 0, C := 0, dropped := false }
  let st1 := advanceSieveStep 1 st0
  let st2 := advanceSieveStep 2 st1
  let st3 := advanceSieveStep 3 st2
  let st4 := advanceSieveStep 4 st3
  let st5 := advanceSieveStep 5 st4
  advanceSieveStep 6 st5

set_option maxRecDepth 200000 in
/-- Exact Modulo-1024 Six-Step Sieve Certificate (Kernel-Verified via `decide`):
    Across all `512` odd residue classes modulo `1024`:
    - Exactly `448` (`87.50%`) drop strictly below `x_0` within `≤ 6` accelerated odd steps.
    - Exactly `64` (`12.50%`) survive into the transition-shell analysis. -/
theorem mod1024_six_step_sieve_counts :
    ((List.range 512).filter (fun k => (runMod1024Sieve k).dropped)).length = 448 ∧
    ((List.range 512).filter (fun k => !(runMod1024Sieve k).dropped)).length = 64 := by
  decide

/-- Algebraic Descent Soundness Theorem:
    Whenever a residue class satisfies `3^m < 2^S` and `C < (2^S - 3^m) * 1024`,
    every integer `x_0 = 1024 * q + r` with `q ≥ 1` (`x_0 > 1024`) strictly descends:
    `3^m * x_0 + C < 2^S * x_0`. -/
theorem mod1024_dropped_implies_strict_descent (m S C q r : ℕ)
    (hq : 1 ≤ q)
    (hpow : 3 ^ m < 2 ^ S)
    (hC : C < (2 ^ S - 3 ^ m) * 1024) :
    3 ^ m * (1024 * q + r) + C < 2 ^ S * (1024 * q + r) := by
  have hx0 : 1024 ≤ 1024 * q + r := by omega
  have hdiff : 1 ≤ 2 ^ S - 3 ^ m := by omega
  have hmul : (2 ^ S - 3 ^ m) * 1024 ≤ (2 ^ S - 3 ^ m) * (1024 * q + r) :=
    Nat.mul_le_mul_left _ hx0
  have hsub : (2 ^ S - 3 ^ m) * (1024 * q + r) =
      2 ^ S * (1024 * q + r) - 3 ^ m * (1024 * q + r) :=
    Nat.sub_mul (2 ^ S) (3 ^ m) (1024 * q + r)
  have hle : 3 ^ m * (1024 * q + r) ≤ 2 ^ S * (1024 * q + r) :=
    Nat.mul_le_mul_right _ (Nat.le_of_lt hpow)
  omega

end BealeCollatz
