module

public import Mathlib
import OAI.NumberTheory.Transcendence.CurvePeriods.PolynomialApproximation
import OAI.NumberTheory.Transcendence.Curves.PeriodBasic

public section

namespace CurvePeriodReplay

open Filter
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.CurvePeriods

private theorem log_ratio_irrational {a b : ℝ} (ha : 1 < a) (hb : 1 < b)
    (hind : ∀ m n : ℕ, 0 < m → 0 < n → a ^ m ≠ b ^ n) :
    Irrational (Real.log a / Real.log b) := by
  by_contra h
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational h
  have la := Real.log_pos ha
  have lb := Real.log_pos hb
  have hd : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  rw [Rat.cast_def, div_eq_div_iff lb.ne' hd.ne'] at hq
  have hn : 0 < (q.num : ℝ) := pos_of_mul_pos_left (hq ▸ mul_pos la hd) lb.le
  have hp : 0 < q.num := by exact_mod_cast hn
  apply hind q.den q.num.toNat q.den_pos (by omega)
  apply Real.log_injOn_pos (by exact pow_pos (by linarith : 0 < a) _)
    (by exact pow_pos (by linarith : 0 < b) _)
  rw [Real.log_pow, Real.log_pow, mul_comm _ (Real.log a), hq]
  rw [show (q.num.toNat : ℝ) = (q.num : ℝ) by exact_mod_cast Int.toNat_of_nonneg hp.le]

private theorem log_period {a : ℝ} (ha : 1 < a) (h : IsAlgebraic ℚ a) :
    Real.log a ∈ PeriodReal := by
  apply mem_periodReal.mpr
  apply Curves.log_mem_periodField
  rw [← Complex.ofReal_exp, Real.exp_log (zero_lt_one.trans ha)]
  exact mem_algebraicClosure_iff.mpr (h.algHom (algebraMap ℝ ℂ).toRatAlgHom)

theorem log_ratio_exponent {a b : ℝ} (ha : 1 < a) (hb : 1 < b)
    (ha' : IsAlgebraic ℚ a) (hb' : IsAlgebraic ℚ b)
    (hind : ∀ m n : ℕ, 0 < m → 0 < n → a ^ m ≠ b ^ n) :
    let t := Real.log a / Real.log b
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ q : ℕ in atTop, ∃ m : ℤ,
      t ≠ m / q ∧ |t - m / q| < q ^ (-w)), (w : EReal)) = 2 :=
  real_curve_period_approximation.irrational _ (div_mem (log_period ha ha') (log_period hb hb'))
    (log_ratio_irrational ha hb hind)

theorem log_two_div_log_three_exponent :
    let t := Real.log 2 / Real.log 3
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ q : ℕ in atTop, ∃ m : ℤ,
      t ≠ m / q ∧ |t - m / q| < q ^ (-w)), (w : EReal)) = 2 := by
  refine log_ratio_exponent (by norm_num) (by norm_num) ?_ ?_ ?_
  · exact_mod_cast (isAlgebraic_ratCast ℚ 2 : IsAlgebraic ℚ ((2 : ℚ) : ℝ))
  · exact_mod_cast (isAlgebraic_ratCast ℚ 3 : IsAlgebraic ℚ ((3 : ℚ) : ℝ))
  · intro m n hm _ he
    have e : (2 : ℕ) ^ m = 3 ^ n := by exact_mod_cast he
    have hd : 2 ∣ (3 : ℕ) ^ n := e ▸ dvd_pow_self 2 hm.ne'
    exact (show ¬ (2 : ℕ) ∣ 3 by decide) (Nat.prime_two.dvd_of_dvd_pow hd)

#print axioms log_ratio_exponent
#print axioms log_two_div_log_three_exponent

end CurvePeriodReplay
