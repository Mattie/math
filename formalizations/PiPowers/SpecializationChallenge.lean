module

public import Mathlib
public import ComparatorChallenges.CurvePeriodApproximation

public section

namespace CurvePeriodReplay

open Filter

theorem pi_pow_exponent (n : ℕ) (hn : 0 < n) :
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ q : ℕ in atTop, ∃ m : ℤ,
      Real.pi ^ n ≠ m / q ∧ |Real.pi ^ n - m / q| < q ^ (-w)), (w : EReal)) = 2 := by
  sorry

theorem pi_squared_exponent :
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ n : ℕ in atTop, ∃ m : ℤ,
      Real.pi ^ 2 ≠ m / n ∧ |Real.pi ^ 2 - m / n| < n ^ (-w)), (w : EReal)) = 2 := by
  sorry

theorem zeta_two_exponent :
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ n : ℕ in atTop, ∃ m : ℤ,
      (riemannZeta 2).re ≠ m / n ∧ |(riemannZeta 2).re - m / n| < n ^ (-w)),
      (w : EReal)) = 2 := by
  sorry

end CurvePeriodReplay
