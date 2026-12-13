module

public import Mathlib

public section

namespace CurvePeriodReplay

open Filter

theorem pi_zpow_exponent (n : ℤ) (hn : n ≠ 0) :
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ q : ℕ in atTop, ∃ m : ℤ,
      Real.pi ^ n ≠ m / q ∧ |Real.pi ^ n - m / q| < q ^ (-w)), (w : EReal)) = 2 := by
  sorry

theorem log_exponent {x : ℝ} (hx : 0 < x) (ha : IsAlgebraic ℚ x) (hne : x ≠ 1) :
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ q : ℕ in atTop, ∃ m : ℤ,
      Real.log x ≠ m / q ∧ |Real.log x - m / q| < q ^ (-w)), (w : EReal)) = 2 := by
  sorry

theorem affine_log_exponent {x a b : ℝ} (hx : 0 < x) (ha : IsAlgebraic ℚ x) (hne : x ≠ 1)
    (hc : IsAlgebraic ℚ a) (hc0 : a ≠ 0) (hb : IsAlgebraic ℚ b) :
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ q : ℕ in atTop, ∃ m : ℤ,
      a * Real.log x + b ≠ m / q ∧ |a * Real.log x + b - m / q| < q ^ (-w)), (w : EReal)) = 2 := by
  sorry

theorem zeta_even_exponent (k : ℕ) (hk : k ≠ 0) :
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ q : ℕ in atTop, ∃ m : ℤ,
      (riemannZeta (2 * k)).re ≠ m / q ∧ |(riemannZeta (2 * k)).re - m / q| < q ^ (-w)), (w : EReal)) = 2 := by
  sorry

end CurvePeriodReplay
