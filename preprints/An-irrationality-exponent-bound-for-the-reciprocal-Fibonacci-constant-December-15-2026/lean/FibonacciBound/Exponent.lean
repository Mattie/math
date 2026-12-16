module

public import FibonacciBound.Transfer
public import FibonacciBound.Witness

@[expose] public section

/- The endpoint is stated entirely with the standard Fibonacci numbers,
   reals and extended reals. No custom predicate occurs in the claim. -/
set_option autoImplicit false
open Filter
noncomputable section
namespace MeasureScout
open Sieve

theorem verified_constants :
    cost Example.pos - cost Example.neg < 49 ∧
    1556 / (16*(49-(cost Example.pos-cost Example.neg))) < (2.761839125:ℝ) := by
  rw [Example.exact_cost]
  norm_num

/-- All numerators are allowed, including unreduced fractions. -/
theorem fib_denominators :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q → ∀ p : ℤ,
      (q:ℝ)^(-(2.761839125:ℝ)) <
        |(∑' i : ℕ, 1 / (Nat.fib (i+1) : ℝ)) - (p:ℝ)/q| := by
  rw [← xi_series]
  exact denominator_bound Example.verified verified_constants.1 _ verified_constants.2

/-- Ordinary irrationality exponent. The approach is unconditional and uses
    the frequent-denominator convention in the curve-period theorem. -/
theorem reciprocal_fibonacci_exponent :
    let x := ∑' j : ℕ, 1 / (Nat.fib (j+1) : ℝ)
    Irrational x ∧
      (⨆ w : ℝ, ⨆ (_ : ∃ᶠ q : ℕ in atTop, ∃ p : ℤ,
        x ≠ p/q ∧ |x-p/q| < q^(-w)), (w : EReal)) < ((2.761839125:ℝ) : EReal) := by
  have h := certified_exponent Example.verified verified_constants.1
  exact ⟨h.1,h.2.trans_lt (EReal.coe_lt_coe_iff.mpr verified_constants.2)⟩

/-- Numerical comparison with the expression reported for the 2002 result. -/
theorem comparison :
    (2.761839125:ℝ) < 2.87341 ∧
      (2.87341:ℝ) < 2 * Real.pi^2 / (Real.pi^2 - 3) ∧
      2 * Real.pi^2 / (Real.pi^2 - 3) < (2.87342:ℝ) := by
  have hl : (3.141592:ℝ)^2 < Real.pi^2 := by nlinarith [Real.pi_gt_d6]
  have hu : Real.pi^2 < (3.141593:ℝ)^2 := by nlinarith [Real.pi_lt_d6,Real.pi_pos]
  have hp : 0 < Real.pi^2 - 3 := by linarith
  exact ⟨by norm_num, (lt_div_iff₀ hp).mpr (by linarith), (div_lt_iff₀ hp).mpr (by linarith)⟩

end MeasureScout
