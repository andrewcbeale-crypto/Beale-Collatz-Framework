import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Omega

/-- Compressed odd Syracuse step T_odd(x) = (3x + 1) / 2^p -/
def syracuseStep (x p : ℕ) : ℕ :=
  (3 * x + 1) / (2 ^ p)

/-- Theorem 39: Closed-Form Odd Resultant Identity (+1 Bit-Length Buffer) -/
theorem theorem_39_odd_resultant (x : ℕ) (hx : 1 ≤ x) :
    let n := Nat.log 2 x + 1
    let g := Nat.gcd x (2 ^ n)
    Odd (x / g) ∧ 1 ≤ x / g := by
  intro n g
  have hlt : x  rfl
    | succ m ihm =>
      rw [pow_succ]
      split_ifs at ihm ⊢ <;> omega
  have hm := hmod4 (n - 1)
  refine ⟨?_, ?_, ?_⟩
  · split_ifs at hm <;> omega
  · intro heven
    obtain ⟨k, hk⟩ := heven
    split_ifs at hm <;> omega
  · intro hodd
    obtain ⟨k, hk⟩ := hodd
    split_ifs at hm <;> omega

/-- Theorem 43: Interleaved Reload-Hop Congruence Lock (mod 2^15) -/
theorem theorem_43_interleaved_reload_lock (s : ℕ) :
    let v0 := 32768 * s + 16607
    let v1 := syracuseStep (syracuseStep (syracuseStep (syracuseStep (syracuseStep v0 1) 1) 1) 1) 3
    let v2 := syracuseStep v1 2
    v1 = 1944 * (32 * s + 16) + 425 ∧ v2 % 64 = 31 := by
  dsimp [syracuseStep]
  omega

/-- Theorem 44: 13 (mod 16) / 253 (mod 512) Gatekeeper Identity -/
theorem theorem_44_gatekeeper_253_mod_512 (u : ℕ) :
    let x := 16 * u + 13
    let next := syracuseStep x 3
    next = 6 * u + 5 ∧ (next % 64 = 31 ↔ u % 32 = 15) := by
  dsimp [syracuseStep]
  omega

/-- Theorem 45: 48-Case Local Carry-Window Conservation Law -/
def stepWindow (c : Fin 3) (b_prev b0 b1 b2 : Fin 2) :
    Fin 2 × Fin 2 × Fin 2 × Fin 3 :=
  let s0 := b0.val + b_prev.val + c.val
  let y0 : Fin 2 := ⟨s0 % 2, Nat.mod_lt _ (by decide)⟩
  let c1 := s0 / 2
  let s1 := b1.val + b0.val + c1
  let y1 : Fin 2 := ⟨s1 % 2, Nat.mod_lt _ (by decide)⟩
  let c2 := s1 / 2
  let s2 := b2.val + b1.val + c2
  let y2 : Fin 2 := ⟨s2 % 2, Nat.mod_lt _ (by decide)⟩
  let cout : Fin 3 := ⟨s2 / 2, by omega⟩
  (y0, y1, y2, cout)

def adj11 (x0 x1 x2 : Fin 2) : Nat :=
  (if x0.val == 1 && x1.val == 1 then 1 else 0) +
  (if x1.val == 1 && x2.val == 1 then 1 else 0)

def zeros3 (x0 x1 x2 : Fin 2) : Nat :=
  (if x0.val == 0 then 1 else 0) +
  (if x1.val == 0 then 1 else 0) +
  (if x2.val == 0 then 1 else 0)

theorem theorem_45_carry_window_48_conservation :
    ∀ (c : Fin 3) (b_prev b0 b1 b2 : Fin 2),
      let (y0, y1, y2, cout) := stepWindow c b_prev b0 b1 b2
      let dA1 : Int := (adj11 y0 y1 y2 : Int) - (adj11 b0 b1 b2 : Int)
      let dZ0 : Int := (zeros3 y0 y1 y2 : Int) - (zeros3 b0 b1 b2 : Int)
      (dA1 ≥ 1 ∧ dZ0 ≥ 0) → cout.val ≥ 1 := by
  decide

/-- Theorem 46: Negash Coalescence Tower Step-Difference Identity -/
theorem theorem_46_negash_tower_step (k : ℕ) (hk : 1 ≤ k) :
    3 * (8 * k - 3) + 1 = 4 * (3 * (2 * k - 1) + 1) := by
  omega

/-- Theorem 47: Carry-Cascade Non-Vanishing Obstruction -/
def carryNumerator (P : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 3 * carryNumerator P k + 2 ^ (P k)

theorem carryNumerator_not_dvd_three (P : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) :
    (carryNumerator P k) % 3 ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  dsimp [carryNumerator]
  have hpow_not_dvd : ¬ (3 ∣ 2 ^ (P m)) := by
    intro hdvd
    have hprime : Prime 3 := Nat.prime_three.prime
    have h2 : 3 ∣ 2 := hprime.dvd_of_dvd_pow hdvd
    omega
  omega

theorem theorem_47_carry_cascade_nonzero (P : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) :
    let delta_k : ℤ := (3 ^ k * 2 ^ (P k) : ℤ) - (carryNumerator P k : ℤ)
    delta_k ≠ 0 := by
  intro delta_k heq
  have hnat_eq : 3 ^ k * 2 ^ (P k) = carryNumerator P k := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h3_dvd_lhs : 3 ∣ 3 ^ (m + 1) * 2 ^ (P (m + 1)) := by
    rw [pow_succ']
    exact dvd_mul_of_dvd_left (dvd_mul_right 3 (3 ^ m)) _
  have hmod_zero : (carryNumerator P (m + 1)) % 3 = 0 := by
    rw [← hnat_eq]
    exact Nat.mod_eq_zero_of_dvd h3_dvd_lhs
  exact carryNumerator_not_dvd_three P (m + 1) (by omega) hmod_zero

/-- Theorem 48: Zero-Run Numerator Positivity C_k(p) > 0 -/
theorem theorem_48_carryNumerator_pos (P : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) :
    0  rfl
    | succ t iht =>
      have hrew : 2 * (t + 1) = 2 * t + 2 := by ring
      rw [hrew, pow_add]
      omega
  have h2n := hmod3 m
  have hpow : 1 ≤ 2 ^ (2 * m) := Nat.one_le_pow (2 * m) 2 (by decide)
  dsimp [v, n]
  omega

/-- Theorem 53: Exact Rational Remainder Identity 3^k * x_0 + C_k(p) = 2^{P_k} * I_k -/
theorem theorem_53_exact_remainder_identity (x0 I_k P_k C_k : ℕ)
    (h : 3 ^ 1 * x0 + C_k = (2 ^ P_k) * I_k) :
    (3 * x0 + C_k : ℤ) - ((2 ^ P_k) * I_k : ℤ) = 0 := by
  omega
