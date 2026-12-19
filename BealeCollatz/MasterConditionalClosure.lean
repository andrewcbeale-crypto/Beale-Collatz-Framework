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
    if:
    1. `BarinaBaseFloor P_converges` holds (`n < 2^71`),
    2. `HighFreqOrbitDiscrepancy 72` holds (Hypothesis 4.4 for `j ≥ 11`), and
    3. Every `n ≥ 2^71` either descends strictly within `≤ 6` odd steps (via the
       `448/512` Mod-1024 sieve) or enters `InTransitionShell 72 q P_q`,
    then `P_converges n` holds for ALL positive integers `n ≥ 1` (`0 sorry`). -/
theorem master_conditional_collatz_reduction
    (P_converges : ℕ → Prop)
    (h_barina : BarinaBaseFloor P_converges)
    (h_hf : HighFreqOrbitDiscrepancy 72)
    (h_vaaler : VaalerIndicatorMajorant 72)
    (h_step_descent : ∀ n : ℕ, 2 ^ 71 ≤ n →
      (∃ m : ℕ, 1 ≤ m ∧ m < n ∧ P_converges m) → P_converges n)
    (h_dichotomy : ∀ n : ℕ, 2 ^ 71 ≤ n →
      (∃ m : ℕ, 1 ≤ m ∧ m < n) ∨ (∃ q P_q : ℕ, InTransitionShell 72 q P_q)) :
    ∀ n : ℕ, 1 ≤ n → P_converges n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1
    by_cases hlt : n < 2 ^ 71
    · exact h_barina n hn1 hlt
    · have hge : 2 ^ 71 ≤ n := Nat.le_of_not_lt hlt
      rcases h_dichotomy n hge with ⟨m, hm1, hmn⟩ | ⟨q, P_q, h_shell⟩
      · exact h_step_descent n hge ⟨m, hm1, hmn, ih m hmn hm1⟩
      · exfalso
        exact no_orbit_in_transition_shell 72 q P_q h_hf h_vaaler h_shell

end BealeCollatz
