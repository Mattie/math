module

public import Mathlib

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

theorem log_ratio_exponent {a b : ℝ} (ha : 1 < a) (hb : 1 < b)
    (ha' : IsAlgebraic ℚ a) (hb' : IsAlgebraic ℚ b)
    (hind : ∀ m n : ℕ, 0 < m → 0 < n → a ^ m ≠ b ^ n) :
    let t := Real.log a / Real.log b
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ q : ℕ in atTop, ∃ m : ℤ,
      t ≠ m / q ∧ |t - m / q| < q ^ (-w)), (w : EReal)) = 2 := by
  sorry

theorem log_two_div_log_three_exponent :
    let t := Real.log 2 / Real.log 3
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ q : ℕ in atTop, ∃ m : ℤ,
      t ≠ m / q ∧ |t - m / q| < q ^ (-w)), (w : EReal)) = 2 := by
  sorry

theorem zeta_exponent (n : ℕ) (hn : 2 ≤ n) :
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ q : ℕ in atTop, ∃ m : ℤ,
      (riemannZeta n).re ≠ m / q ∧ |(riemannZeta n).re - m / q| < q ^ (-w)), (w : EReal)) = 2 := by
  sorry

theorem zeta_odd_exponent (j : ℕ) :
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ q : ℕ in atTop, ∃ m : ℤ,
      (riemannZeta (2 * j + 3)).re ≠ m / q ∧ |(riemannZeta (2 * j + 3)).re - m / q| < q ^ (-w)), (w : EReal)) = 2 := by
  sorry

theorem catalan_exponent :
    let G : ℝ := ∑' m : ℕ, (-1 : ℝ)^m / (2*(m : ℝ)+1)^2
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ q : ℕ in atTop, ∃ m : ℤ,
      G ≠ m / q ∧ |G - m / q| < q ^ (-w)), (w : EReal)) = 2 := by
  sorry

end CurvePeriodReplay
