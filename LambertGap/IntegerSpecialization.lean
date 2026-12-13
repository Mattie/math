module

public import LambertGap.Statement
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Clearing the denominator of an integer polynomial at a rational point. -/

open scoped BigOperators
open Filter Polynomial

namespace LambertGap

def clearedEval (p : ℤ[X]) (a b : ℕ) : ℤ :=
  ∑ i ∈ p.support, p.coeff i * (a : ℤ) ^ i * (b : ℤ) ^ (p.natDegree - i)

theorem cast_clearedEval (p : ℤ[X]) {a b : ℕ} (hb : 0 < b) :
    (clearedEval p a b : ℝ) =
      (b : ℝ) ^ p.natDegree * p.eval₂ (Int.castRingHom ℝ) ((a : ℝ) / b) := by
  classical
  rw [clearedEval, Int.cast_sum, Polynomial.eval₂_eq_sum, Polynomial.sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hd : i ≤ p.natDegree := le_natDegree_of_ne_zero (mem_support_iff.mp hi)
  have hexp : p.natDegree = p.natDegree - i + i := by omega
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
  push_cast
  change (p.coeff i : ℝ) * (a : ℝ) ^ i * (b : ℝ) ^ (p.natDegree - i) =
    (b : ℝ) ^ p.natDegree * ((p.coeff i : ℝ) * ((a : ℝ) / b) ^ i)
  conv_rhs => rw [hexp, pow_add, div_pow]
  field_simp

/-- Every nonzero integer polynomial evaluation at `a/b` has absolute value at least
`b ^ (-p.natDegree)` once its denominator is cleared. -/
theorem one_le_cleared_abs_eval (p : ℤ[X]) {a b : ℕ} (hb : 0 < b)
    (hne : p.eval₂ (Int.castRingHom ℝ) ((a : ℝ) / b) ≠ 0) :
    1 ≤ (b : ℝ) ^ p.natDegree * |p.eval₂ (Int.castRingHom ℝ) ((a : ℝ) / b)| := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hz : clearedEval p a b ≠ 0 := by
    intro hz
    have hcast := cast_clearedEval p (a := a) hb
    rw [hz, Int.cast_zero] at hcast
    exact (mul_ne_zero (pow_ne_zero _ hb'.ne') hne) hcast.symm
  have habs : (1 : ℤ) ≤ |clearedEval p a b| := by
    have := abs_pos.mpr hz
    omega
  have hre : (1 : ℝ) ≤ |(clearedEval p a b : ℝ)| := by exact_mod_cast habs
  simpa only [cast_clearedEval p hb, abs_mul, abs_of_pos (pow_pos hb' _)] using hre

/-- The final specialization step of the determinant method. The inputs are the
polynomials furnished under a proposed rational value and a negative log bound for
their denominator-cleared evaluations. -/
theorem irrational_of_specialized_polynomials {a b : ℕ} (hb : 0 < b)
    (hforms : ∀ y : ℚ, (y : ℝ) = lambertValue ((a : ℝ) / b) →
      ∃ P : ℕ → ℤ[X], ∀ᶠ n : ℕ in atTop,
        (P n).eval₂ (Int.castRingHom ℝ) ((a : ℝ) / b) ≠ 0 ∧
          Real.log |(P n).eval₂ (Int.castRingHom ℝ) ((a : ℝ) / b)| +
            (P n).natDegree * Real.log (b : ℝ) < 0) :
    Irrational (lambertValue ((a : ℝ) / b)) := by
  rintro ⟨y, hy⟩
  obtain ⟨P, hP⟩ := hforms y hy
  obtain ⟨n, hn, hbound⟩ := hP.exists
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hlog := Real.log_nonneg (one_le_cleared_abs_eval (P n) hb hn)
  rw [Real.log_mul (pow_ne_zero _ hb'.ne') (abs_ne_zero.mpr hn), Real.log_pow] at hlog
  linarith

/-- Convert the logarithmic ratio in the paper into the negative rate required
for the denominator-cleared integer. -/
theorem negative_log_budget {a b : ℕ} {A D E K : ℝ} (hab : 1 < a) (hden : 0 < K + E)
    (hratio : Real.log (b : ℝ) / Real.log (a : ℝ) < (A + E - D) / (K + E)) :
    (K + E) * Real.log (b : ℝ) - (A + E - D) * Real.log (a : ℝ) < 0 := by
  have ha : 1 < (a : ℝ) := by exact_mod_cast hab
  have h := (div_lt_div_iff₀ (Real.log_pos ha) hden).mp hratio
  exact sub_neg.mpr (by simpa only [mul_comm (Real.log (b : ℝ)) (K + E)] using h)

end LambertGap
