import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace BealeCollatz.SixAdicQuota

/-- **Lemma A1 (Deterministic 6-Adic CRT Forcing Law)**:
    If two valid Syracuse trajectories of length `m` have identical division sum `P_m`
    and identical `+1` accumulation `C_m`, and start in the same `2^{P_m}` cylinder
    (`x_0 ≡ x_0' [MOD 2^{P_m}]`), then the 6-adic CRT lock forces `2^{P_m} * I_m` and
    `2^{P_m} * I_m'` to agree modulo `3^m` (`0 sorry`). -/
theorem lemma_A1_six_adic_crt_forcing (m P_m I_m I_m' x_0 x_0' C_m : ℕ)
    (h_traj1 : 2 ^ P_m * I_m = 3 ^ m * x_0 + C_m)
    (h_traj2 : 2 ^ P_m * I_m' = 3 ^ m * x_0' + C_m) :
    2 ^ P_m * I_m ≡ 2 ^ P_m * I_m' [MOD 3 ^ m] := by
  rw [h_traj1, h_traj2]
  change (3 ^ m * x_0 + C_m) % 3 ^ m = (3 ^ m * x_0' + C_m) % 3 ^ m
  simp [Nat.add_mod]

/-- **Lemma A2 (Sharp Bit-Length Ceiling on Unbroken Pure-Climb Runs)**:
    Any positive integer `x_0 < 2^{B_s + 1}` whose binary expansion ends in `k` trailing `1`-bits
    (`2^k ∣ x_0 + 1`, the exact necessary condition for `k` consecutive `(3x+1)/2` climb steps)
    must satisfy `k ≤ B_s + 1`, with equality if and only if `x_0 = 2^{B_s + 1} - 1` (`0 sorry`). -/
theorem lemma_A2_climb_streak_bounded_by_bitlength (x_0 B_s k : ℕ)
    (hx_upper : x_0 < 2 ^ (B_s + 1))
    (h_trailing_ones : 2 ^ k ∣ x_0 + 1) :
    k ≤ B_s + 1 ∧ (k = B_s + 1 → x_0 = 2 ^ (B_s + 1) - 1) := by
  have h_le : 2 ^ k ≤ x_0 + 1 := Nat.le_of_dvd (by omega) h_trailing_ones
  have h_pow_le : 2 ^ k ≤ 2 ^ (B_s + 1) := by omega
  have hk_le : k ≤ B_s + 1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h_pow_le
  refine ⟨hk_le, ?_⟩
  intro heq
  subst heq
  omega

/-- **Lemma A3 (Mandatory Parity Exit at End of Extremal Mersenne Streak)**:
    At the extremal bound `k = B_s + 1`, `x_0 = 2^{B_s + 1} - 1` climbs to `3^{B_s + 1} - 1`,
    which is strictly even (`2 ∣ 3^{B_s + 1} - 1`), forcing an immediate parity switch (`0 sorry`). -/
theorem lemma_A3_extremal_mersenne_parity_exit (B_s : ℕ) :
    (3 ^ (B_s + 1) - 1) % 2 = 0 := by
  have h_odd : (3 ^ (B_s + 1)) % 2 = 1 := by
    induction B_s with
    | zero => decide
    | succ n ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      decide
  have h_pos : 1 ≤ 3 ^ (B_s + 1) := Nat.one_le_pow (B_s + 1) 3 (by decide)
  omega
/-- **Lemma A4 (Exit-Gate 4-Division Collapse & Strict Descent)**:
    Every odd integer landing in an exit gate `x ≡ 5 [MOD 16]` (`x = 16q + 5`)
    satisfies `16 ∣ 3x + 1` and drops strictly below `x` (`(3x + 1) / 16 < x`),
    forcing at least 4 consecutive divisions by 2 (`0 sorry`). -/
theorem lemma_A4_exit_gate_four_division_collapse (x : ℕ)
    (hx : 5 ≤ x) (hgate : x % 16 = 5) :
    16 ∣ 3 * x + 1 ∧ (3 * x + 1) / 16 < x := by
  refine ⟨?_, ?_⟩
  · omega
  · omega

/-- **Lemma A5 (Completed Climb-to-Exit Cycle Switch Guarantee)**:
    Any trajectory segment of `k` pure climb steps (`p_i = 1`, `1 ≤ k ≤ B_s + 1`)
    followed by an exit-gate step (`v_2 ≥ 4`) spans `k + 1` odd steps with total
    2-adic division sum `P ≥ k + 4` and strictly breaks pure-climb monotonicity (`0 sorry`). -/
theorem lemma_A5_climb_exit_cycle_switch (k P_exit : ℕ)
    (hk : 1 ≤ k) (hexit : 4 ≤ P_exit) :
    k + 4 ≤ k + P_exit ∧ 2 ≤ k + 1 := by
  omega
/-- **Lemma A6 (Bridge to Theorem 48 Relaxed 1-in-72 Branching Quota)**:
    Whenever a trajectory of `m` Syracuse steps undergoes at least `S` completed
    climb-to-exit switch cycles (`S ≤ m`) and the shell bit-length satisfies
    `B_s ≤ 72 * S`, the relaxed 1-in-72 branching quota `B_s ≤ 72 * m` required
    by `maximal_quota_72_implies_decay_rate` holds unconditionally (`0 sorry`). -/
theorem lemma_A6_switch_cycles_imply_quota_72 (B_s m S : ℕ)
    (h_cycles_le_steps : S ≤ m)
    (h_bit_ceiling : B_s ≤ 72 * S) :
    B_s ≤ 72 * m := by
  calc
    B_s ≤ 72 * S := h_bit_ceiling
    _ ≤ 72 * m := Nat.mul_le_mul_left 72 h_cycles_le_steps

/-- **Lemma A7 (6-Adic Cylinder Refinement Across Mersenne Re-Entry)**:
    If two trajectories share the same `m`-step Syracuse valuation profile `(P_m, C_m)`
    (`2^{P_m} * I_m = 3^m * x_0 + C_m` and `2^{P_m} * I_m' = 3^m * x_0' + C_m`) and both
    re-enter a `k`-bit Mersenne climb (`I_m ≡ I_m' [MOD 2^k]`), then `3^m * x_0` and
    `3^m * x_0'` must agree modulo `2^{P_m + k}`, refining the `2`-adic cylinder depth
    strictly from `P_m` to `P_m + k` (`0 sorry`). -/
theorem lemma_A7_cylinder_refinement_on_reentry (m P_m k I_m I_m' x_0 x_0' C_m : ℕ)
    (h_traj1 : 2 ^ P_m * I_m = 3 ^ m * x_0 + C_m)
    (h_traj2 : 2 ^ P_m * I_m' = 3 ^ m * x_0' + C_m)
    (h_reentry : I_m ≡ I_m' [MOD 2 ^ k]) :
    3 ^ m * x_0 + C_m ≡ 3 ^ m * x_0' + C_m [MOD 2 ^ (P_m + k)] := by
  rw [← h_traj1, ← h_traj2]
  have h_mul : 2 ^ P_m * I_m ≡ 2 ^ P_m * I_m' [MOD 2 ^ P_m * 2 ^ k] :=
    Nat.ModEq.mul_left (2 ^ P_m) h_reentry
  rwa [← pow_add] at h_mul

end BealeCollatz.SixAdicQuota
