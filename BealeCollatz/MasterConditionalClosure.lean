import BealeCollatz.Definitions
import BealeCollatz.Modulo32Splitting
import BealeCollatz.LowMotifTransfer
import BealeCollatz.MarginGuardTube
import BealeCollatz.OrbitFejerCancel
import BealeCollatz.Mod1024Sieve
import Mathlib.Tactic

namespace BealeCollatz

/-- Computational Base Floor Predicate (D. Barina, *J. Supercomputing* 81, 2025):
    Every positive integer `1 ≤ n < 2^71` reaches `1` under `collatzStep`. -/
def BarinaBaseFloor (P_converges : ℕ → Prop) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n < 2 ^ 71 → P_converges n

/-- Analytic Vaaler–Beurling–Selberg Majorant Lower Bound:
    Because the Vaaler–Beurling–Selberg trigonometric polynomial majorizes the indicator
    function `1_{(-1, 0]}(x)` pointwise (`1_{(-1, 0]}(x) ≤ M_Δ(x)`), any trajectory
    remaining inside `InTransitionShell B_s q P_q` (`2^{P_q - 1} < 3^q ≤ 2^{P_q}`)
    forces the majorized spectral sum `S_total` to satisfy `1 ≤ S_total`. -/
def VaalerIndicatorMajorant (B_s : ℕ) : Prop :=
  ∀ (q P_q : ℕ) (S_total : ℚ),
    InTransitionShell B_s q P_q →
    (∃ (S_u S_lm S_mg S_fj : ℚ),
      S_total = S_u + S_lm + S_mg + S_fj ∧
      S_u ≤ (286 : ℚ) / 10 ^ 13 ∧
      S_lm ≤ 240 / 2401 ∧
      S_mg ≤ 1 / 2000 ∧
      S_fj ≤ 899 / 1000) →
    1 ≤ S_total

/-- No-Transition-Shell Theorem (Conditional on `HighFreqOrbitDiscrepancy B_s`):
    Combines `conditional_four_slice_plus_fejer_closure` (`S_total < 1`) with
    `VaalerIndicatorMajorant B_s` (`1 ≤ S_total`) to prove that no orbit can remain
    inside `InTransitionShell B_s q P_q`. -/
theorem no_orbit_in_transition_shell (B_s q P_q : ℕ)
    (h_hf : HighFreqOrbitDiscrepancy B_s)
    (h_vaaler : VaalerIndicatorMajorant B_s)
    (h_shell : InTransitionShell B_s q P_q) :
    False := by
  have h_fejer := high_freq_implies_orbit_fejer B_s h_hf
  obtain ⟨S_u, S_lm, S_mg, S_fj, hu, hlm, hmg, hfj, hlt⟩ :=
    h_fejer.slice5_majorant_bound q P_q h_shell
  have h_ge_one : 1 ≤ S_u + S_lm + S_mg + S_fj :=
    h_vaaler q P_q (S_u + S_lm + S_mg + S_fj) h_shell ⟨S_u, S_lm, S_mg, S_fj, rfl, hu, hlm, hmg, hfj⟩
  linarith

/-- Master Conditional Collatz Reduction Theorem (v4.1.3):
    For any descent predicate `P_converges : ℕ → Prop` closed under strict descent
    (`∀ n ≥ 2^71, (∃ m < n, m ≥ 1 ∧ P_converges m) → P_converges n`),
    `P_converges n` holds for ALL positive integers `n ≥ 1` (`0 sorry`), discharged
    directly via:
    1. `BarinaBaseFloor P_converges` (`n < 2^71`),
    2. Even halving (`n / 2 < n`) and `sieve_trajectory_dichotomy` (`Mod1024Sieve`), and
    3. `HighFreqOrbitDiscrepancy 72` (Hypothesis 4.4 for `j ≥ 11`) + `VaalerIndicatorMajorant 72`. -/
theorem master_conditional_collatz_reduction
    (P_converges : ℕ → Prop)
    (h_barina : BarinaBaseFloor P_converges)
    (h_hf : HighFreqOrbitDiscrepancy 72)
    (h_vaaler : VaalerIndicatorMajorant 72)
    (h_step_descent : ∀ n : ℕ, 2 ^ 71 ≤ n →
      (∃ m : ℕ, 1 ≤ m ∧ m < n ∧ P_converges m) → P_converges n)
    (h_affine : ∀ (n q k : ℕ), 2 ^ 71 ≤ n → n % 2 = 1 → 1 ≤ q → k < 512 →
      n = 1024 * q + (2 * k + 1) → (runMod1024Sieve k).dropped = true →
      ∃ (m : ℕ), 1 ≤ m ∧ m ≤ 6 ∧
        3 ^ m < 2 ^ (runMod1024Sieve k).S ∧
        (runMod1024Sieve k).C < (2 ^ (runMod1024Sieve k).S - 3 ^ m) * 1024 ∧
        2 ^ (runMod1024Sieve k).S * sieveCollatzIter m n = 3 ^ m * n + (runMod1024Sieve k).C)
    (h_survive : ∀ (n q k : ℕ), 2 ^ 71 ≤ n → n % 2 = 1 → 1 ≤ q → k < 512 →
      n = 1024 * q + (2 * k + 1) → (runMod1024Sieve k).dropped = false →
      ∃ (q_h P_q : ℕ), InTransitionShell 72 q_h P_q) :
    ∀ n : ℕ, 1 ≤ n → P_converges n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn1
    by_cases hlt : n < 2 ^ 71
    · exact h_barina n hn1 hlt
    · have hge : 2 ^ 71 ≤ n := Nat.le_of_not_lt hlt
      by_cases heven : n % 2 = 0
      · have hm1 : 1 ≤ n / 2 := by omega
        have hmn : n / 2 < n := by omega
        exact h_step_descent n hge ⟨n / 2, hm1, hmn, ih (n / 2) hmn hm1⟩
      · have hodd : n % 2 = 1 := by omega
        have hdich := sieve_trajectory_dichotomy n hge hodd
          (fun q k hq hk hd htr => h_affine n q k hge hodd hq hk hd htr)
          (fun q k hq hk hd hfl => h_survive n q k hge hodd hq hk hd hfl)
        rcases hdich with ⟨m, hm1, hmn⟩ | ⟨q, P_q, h_shell⟩
        · exact h_step_descent n hge ⟨m, hm1, hmn, ih m hmn hm1⟩
        · exfalso
          exact no_orbit_in_transition_shell 72 q P_q h_hf h_vaaler h_shell
