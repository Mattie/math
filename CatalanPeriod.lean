module

public import Mathlib
import CatalanPath
import OAI.NumberTheory.Catalan.Results.Conclusions
import OAI.NumberTheory.Transcendence.CurvePeriods.PolynomialApproximation

public section

namespace CurvePeriodReplay

open Filter
open OAI.NumberTheory.Transcendence.CurvePeriods

theorem catalan_exponent :
    let G : ℝ := ∑' m : ℕ, (-1 : ℝ)^m / (2*(m : ℝ)+1)^2
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ q : ℕ in atTop, ∃ m : ℤ,
      G ≠ m / q ∧ |G - m / q| < q ^ (-w)), (w : EReal)) = 2 := by
  have hi : Irrational (∑' m : ℕ, (-1 : ℝ)^m / (2*(m : ℝ)+1)^2) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      OAI.InternalCatalan.catalan_irrational
  exact real_curve_period_approximation.irrational _ catalan_period hi

end CurvePeriodReplay
