module

public import CertifiedEstimate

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

open FibFrame.Gates FibonacciSpacing

private theorem inner_lt :
    (Numeric.ν:ℝ) < 2759639 / 1000000 := by
  norm_num [Numeric.ν]

/-- Theorem 1 of the accompanying paper. -/
theorem exponent_bound :
    Irrational reciprocalSum ∧
      irrationalityExponent reciprocalSum < ((2759639 / 1000000 : ℝ) : EReal) := by
  refine ⟨certified_estimate.1, lt_of_le_of_lt ?_ (EReal.coe_lt_coe_iff.mpr inner_lt)⟩
  unfold irrationalityExponent
  refine iSup_le fun w => iSup_le fun hw => EReal.coe_le_coe_iff.mpr ?_
  by_contra! hw'
  exact excludes_exceptional (weaken (show Exceptional sumFib w from hw) hw')

/-- The eventual lower bound in Theorem 1, with no coprimality condition. -/
theorem all_numerators :
    ∃ N : ℕ, 0 < N ∧ ∀ q : ℕ, N ≤ q → ∀ p : ℤ,
      |reciprocalSum - (p : ℝ) / (q : ℝ)| > 1 / (q : ℝ) ^ (2759639 / 1000000 : ℝ) := by
  obtain ⟨N,hN,hd⟩ := all_at_test_exponent
  refine ⟨N+1, Nat.succ_pos _, fun q hq p => lt_of_lt_of_le ?_ (hd q (by omega) p)⟩
  have hq' : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  rw [one_div, one_div, ← Real.rpow_neg (Nat.cast_nonneg _), ← Real.rpow_neg (Nat.cast_nonneg _)]
  exact Real.rpow_lt_rpow_of_exponent_lt hq' (neg_lt_neg inner_lt)

#print axioms exponent_bound
#print axioms all_numerators
end ReciprocalFibonacci
