module

public import Mathlib
import OAI.NumberTheory.Transcendence.CurvePeriods.ApproximationAndSubspace
import OAI.NumberTheory.Transcendence.CurvePeriods.PolynomialApproximation

public section

namespace CurvePeriodReplay

open Filter
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.CurvePeriods

private theorem pi_pow_period (n : ℕ) : Real.pi ^ n ∈ PeriodReal :=
  pow_mem (show Real.pi ∈ PeriodReal from Approx.PiPeriod.assembled) n

private theorem pi_pow_irrational (n : ℕ) (hn : 0 < n) : Irrational (Real.pi ^ n) :=
  ((show Transcendental ℚ Real.pi from Approx.PiTranscendental.assembled).pow hn).irrational

theorem pi_pow_exponent (n : ℕ) (hn : 0 < n) :
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ q : ℕ in atTop, ∃ m : ℤ,
      Real.pi ^ n ≠ m / q ∧ |Real.pi ^ n - m / q| < q ^ (-w)), (w : EReal)) = 2 :=
  real_curve_period_approximation.irrational _ (pi_pow_period n) (pi_pow_irrational n hn)

theorem pi_squared_exponent :
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ n : ℕ in atTop, ∃ m : ℤ,
      Real.pi ^ 2 ≠ m / n ∧ |Real.pi ^ 2 - m / n| < n ^ (-w)), (w : EReal)) = 2 :=
  pi_pow_exponent 2 (by decide)

private theorem zeta_two_re : (riemannZeta 2).re = Real.pi ^ 2 / 6 := by
  have h : riemannZeta 2 = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by
    rw [riemannZeta_two]
    simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
  exact (congrArg Complex.re h).trans (Complex.ofReal_re _)

theorem zeta_two_exponent :
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ n : ℕ in atTop, ∃ m : ℤ,
      (riemannZeta 2).re ≠ m / n ∧ |(riemannZeta 2).re - m / n| < n ^ (-w)),
      (w : EReal)) = 2 := by
  rw [zeta_two_re]
  have hSix : (6 : ℝ) ∈ PeriodReal := PeriodReal.natCast_mem 6
  have hSix' : (6 : ℕ) ≠ 0 := by decide
  have hi : Irrational (Real.pi ^ 2 / (6 : ℝ)) :=
    (irrational_div_natCast_iff (x := Real.pi ^ 2) (n := 6)).mpr
      ⟨hSix', pi_pow_irrational 2 (by decide)⟩
  exact real_curve_period_approximation.irrational _ (div_mem (pi_pow_period 2) hSix) hi

#print axioms OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent
#print axioms pi_pow_exponent
#print axioms pi_squared_exponent
#print axioms zeta_two_exponent

end CurvePeriodReplay
