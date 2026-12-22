import Mathlib.Tactic

namespace BealeCollatz

/-- Compressed Syracuse / Collatz step: `n / 2` if even, `(3 * n + 1) / 2` if odd. -/
def compressedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `s`-fold iteration of the compressed Collatz step. -/
def compressedIter : ℕ → ℕ → ℕ
  | 0, n => n
  | s + 1, n => compressedStep (compressedIter s n)

/-- Number of odd compressed steps taken during the first `s` steps starting from `r`. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | s + 1, r =>
      oddCount s r + if compressedIter s r % 2 = 0 then 0 else 1

/-- Single-step parity invariance and linear expansion for `2^(k + 1) * q + r`. -/
lemma compressedStep_two_pow (k q r : ℕ) :
    compressedStep (2 ^ (k + 1) * q + r) =
      (if r % 2 = 0 then 1 else 3) * 2 ^ k * q + compressedStep r := by
  have hpow : 2 ^ (k + 1) * q + r = 2 * (2 ^ k * q) + r := by
    rw [pow_succ']
    ring
  unfold compressedStep
  have hmod : (2 ^ (k + 1) * q + r) % 2 = r % 2 := by
    rw [hpow]
    omega
  rw [hmod]
  split_ifs with hr
  · rw [hpow]
    omega
  · have hodd : 3 * (2 ^ (k + 1) * q + r) + 1 = 2 * (3 * 2 ^ k * q) + (3 * r + 1) := by
      rw [hpow]
      ring
    rw [hodd]
    omega

/--
**Core Affine Stride Theorem (Validates `stride24_exact.npz` at `k = 24, s = 24`):**
For any `s ≤ k`, `s` compressed Collatz steps on `2^k * q + r` decompose exactly into
`3^(oddCount s r) * 2^(k - s) * q + compressedIter s r`.
-/
theorem compressedIter_affine (s k q r : ℕ) (hsk : s ≤ k) :
    compressedIter s (2 ^ k * q + r) =
      3 ^ oddCount s r * 2 ^ (k - s) * q + compressedIter s r := by
  induction s generalizing k r with
  | zero =>
      simp [compressedIter, oddCount]
  | succ s ih =>
      have hk1 : 1 ≤ k := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk1
      have hsm : s ≤ m := by omega
      have hsub : m + 1 - (s + 1) = m - s := by omega
      have hcomm : compressedIter (s + 1) (2 ^ (m + 1) * q + r) =
          compressedIter s (compressedStep (2 ^ (m + 1) * q + r)) := by
        induction s with
        | zero => rfl
        | succ s ihs =>
            simp only [compressedIter]
            rw [ihs (by omega) (by omega)]
      have hcomm_r : compressedIter (s + 1) r = compressedIter s (compressedStep r) := by
        induction s with
        | zero => rfl
        | succ s ihs =>
            simp only [compressedIter]
            rw [ihs (by omega) (by omega)]
      have hodd_step : oddCount (s + 1) r =
          (if r % 2 = 0 then 0 else 1) + oddCount s (compressedStep r) := by
        induction s with
        | zero =>
            simp [oddCount, compressedIter]
        | succ s ihs =>
            simp only [oddCount]
            rw [ihs (by omega) (by omega), hcomm_r]
            ring
      rw [hcomm, compressedStep_two_pow, ih m ((if r % 2 = 0 then 1 else 3) * q) (compressedStep r) hsm]
      rw [hsub, hodd_step, ← hcomm_r]
      split_ifs with hr
      · simp only [zero_add, one_mul]
        ring
      · rw [pow_add, pow_one]
        ring

/--
**24-Bit Stride Specialization (`k = 24, s = 24`):**
Matches `m_hi, m_lo = mul_128_by_u64(rem, 3^q) + c_tab[low24]` in `gpu_verify_71_72_purist68.py`.
-/
theorem stride24_exact_formula (q low24 : ℕ) :
    compressedIter 24 (2 ^ 24 * q + low24) =
      3 ^ oddCount 24 low24 * q + compressedIter 24 low24 := by
  have h := compressedIter_affine 24 24 q low24 (le_refl 24)
  simpa using h

/--
**Mod-`2^k` Sieve Soundness Theorem (Validates `sieve_mod48_exact.npy` at `k = 48`):**
If a residue `r < 2^k` satisfies `3^(oddCount s r) ≤ 2^s` and `compressedIter s r < r`
for some `s ≤ k`, then every integer `n = 2^k * q + r` descends strictly below `n`
in `s` compressed steps.
-/
theorem sieve_residue_strict_descent (s k q r : ℕ) (hsk : s ≤ k)
    (h_contraction : 3 ^ oddCount s r ≤ 2 ^ s)
    (h_base_drop : compressedIter s r < r) :
    compressedIter s (2 ^ k * q + r) < 2 ^ k * q + r := by
  rw [compressedIter_affine s k q r hsk]
  have hpow_split : 2 ^ k = 2 ^ s * 2 ^ (k - s) := by
    rw [← pow_add]
    congr 1
    omega
  have hmul : 3 ^ oddCount s r * 2 ^ (k - s) * q ≤ 2 ^ k * q := by
    rw [hpow_split]
    calc
      3 ^ oddCount s r * 2 ^ (k - s) * q
          ≤ 2 ^ s * 2 ^ (k - s) * q := by gcongr
      _ = 2 ^ s * 2 ^ (k - s) * q := rfl
  omega

end BealeCollatz
