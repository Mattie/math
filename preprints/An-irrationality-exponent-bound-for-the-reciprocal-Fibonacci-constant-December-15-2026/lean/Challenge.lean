module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic

@[expose] public section

/-! # The irrationality exponent of the reciprocal Fibonacci constant is less than 2.761839125

The reciprocal Fibonacci constant is irrational and its ordinary irrationality
exponent is strictly below 2.761839125. The same decimal exponent yields an
eventual lower bound valid for every numerator. The mathematical proof uses
rational interpolation and a finite Fibonacci-factorial certificate.
-/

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
  sorry

/-- The eventual lower bound in Theorem 1, with no coprimality condition. -/
theorem all_numerators :
    ∃ N : ℕ, 0 < N ∧ ∀ q : ℕ, N ≤ q → ∀ p : ℤ,
      |reciprocalSum - (p : ℝ) / (q : ℝ)| > 1 / (q : ℝ) ^ (2761839125 / 1000000000 : ℝ) := by
  sorry

end ReciprocalFibonacci

