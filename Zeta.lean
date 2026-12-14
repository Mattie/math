module

public import Mathlib
import ElementaryPeriods
import OAI.NumberTheory.Transcendence.CurvePeriods.PolynomialApproximation
import OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations
import OAI.NumberTheory.Transcendence.Proofs.HoffmanBasis
import PathZeta

public section

namespace CurvePeriodReplay

open Filter
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.CurvePeriods

open OAI.NumberTheory.Transcendence.MixedTate

private theorem real_zeta (j : ℕ) :
    riemannZeta (2 * j + 3) = ((riemannZeta (2 * j + 3)).re : ℂ) := by
  symm
  apply Complex.conj_eq_iff_re.mp
  rw [← riemannZeta_conj]
  rw [show (2 : ℂ) * j + 3 = ((2 * j + 3 : ℕ) : ℂ) by push_cast; rfl, map_natCast]

private theorem odd_irrational (j : ℕ) : Irrational (riemannZeta (2 * j + 3)).re := by
  have h := Hoffman.PiOddIndependent.assembled
  unfold Hoffman.PiOddIndependent at h
  have ht : Transcendental qbar (riemannZeta (2 * j + 3)) := h.transcendental (some j)
  by_contra hr
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hr
  rw [real_zeta j, hq, Complex.ofReal_ratCast] at ht
  exact ht (isAlgebraic_ratCast qbar q)

theorem zeta_odd_exponent (j : ℕ) :
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ q : ℕ in atTop, ∃ m : ℤ,
      (riemannZeta (2 * j + 3)).re ≠ m / q ∧ |(riemannZeta (2 * j + 3)).re - m / q| < q ^ (-w)), (w : EReal)) = 2 := by
  have hm := zeta_path_period j
  rw [real_zeta j] at hm
  exact real_curve_period_approximation.irrational _ (mem_periodReal.mpr hm) (odd_irrational j)

theorem zeta_exponent (n : ℕ) (hn : 2 ≤ n) :
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ q : ℕ in atTop, ∃ m : ℤ,
      (riemannZeta n).re ≠ m / q ∧ |(riemannZeta n).re - m / q| < q ^ (-w)), (w : EReal)) = 2 := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [show (n : ℂ) = 2 * k by exact_mod_cast (show n = 2 * k by omega)]
    exact zeta_even_exponent k (by omega)
  · rw [show (n : ℂ) = 2 * ((k - 1 : ℕ) : ℂ) + 3 by
      exact_mod_cast (show n = 2 * (k - 1) + 3 by omega)]
    exact zeta_odd_exponent (k - 1)

end CurvePeriodReplay
