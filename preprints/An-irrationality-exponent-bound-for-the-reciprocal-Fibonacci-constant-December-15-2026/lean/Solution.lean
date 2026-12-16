module

public import FibonacciBound.Exponent

@[expose] public section

set_option autoImplicit false

open Filter

namespace ReciprocalFibonacci

/-- The sum starts with both copies of 1, at indices 1 and 2. -/
noncomputable def reciprocalSum : ℝ :=
  ∑' j : ℕ, (1 : ℝ) / (Nat.fib (j + 1) : ℝ)

/-- The ordinary irrationality exponent, expressed by unbounded denominators.
For an irrational value and positive exponents, allowing unreduced fractions
gives the same supremum as restricting to reduced fractions. -/
noncomputable def irrationalityExponent (x : ℝ) : EReal :=
  ⨆ w : ℝ, ⨆ (_ : ∃ᶠ q : ℕ in atTop, ∃ p : ℤ,
    x ≠ (p : ℝ) / (q : ℝ) ∧ |x - (p : ℝ) / (q : ℝ)| < (q : ℝ) ^ (-w)),
    (w : EReal)

/-- Theorem 1 of the accompanying paper. -/
theorem exponent_bound :
    Irrational reciprocalSum ∧
      irrationalityExponent reciprocalSum < ((2761839125 / 1000000000 : ℝ) : EReal) := by
  have h : (2761839125 / 1000000000 : ℝ) = (2.761839125 : ℝ) := by norm_num
  rw [h]
  exact MeasureScout.reciprocal_fibonacci_exponent

/-- The eventual lower bound in Theorem 1, with no coprimality condition. -/
theorem all_numerators :
    ∃ N : ℕ, 0 < N ∧ ∀ q : ℕ, N ≤ q → ∀ p : ℤ,
      |reciprocalSum - (p : ℝ) / (q : ℝ)| > 1 / (q : ℝ) ^ (2761839125 / 1000000000 : ℝ) := by
  have h : (2761839125 / 1000000000 : ℝ) = (2.761839125 : ℝ) := by norm_num
  obtain ⟨N, hN⟩ := MeasureScout.fib_denominators
  refine ⟨N + 1, Nat.succ_pos _, ?_⟩
  intro q hq p
  rw [h, one_div, ← Real.rpow_neg (Nat.cast_nonneg q)]
  exact hN q (by omega) p

end ReciprocalFibonacci

