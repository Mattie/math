module

public import Arithmetic

@[expose] public section
set_option autoImplicit false
open Filter
namespace ReciprocalDensity

/-- Both copies of 1 are included. The ordinary exponent uses unbounded denominators. -/
theorem exponent_bound :
    let x : ℝ := ∑' n : ℕ, 1 / (Nat.fib (n+1) : ℝ)
    Irrational x ∧
      (⨆ w : ℝ, ⨆ (_ : ∃ᶠ q : ℕ in atTop, ∃ p : ℤ,
        x ≠ p/q ∧ |x-p/q| < (q:ℝ)^(-w)), (w:EReal)) <
      ((2761370080160103797 / 1000000000000000000 : ℝ) : EReal) := by
  have h := MeasureScout.Exact.exponent_bound
  refine ⟨h.1, h.2.trans_lt (EReal.coe_lt_coe_iff.mpr ?_)⟩
  rw [show (2761370080160103797 / 1000000000000000000 : ℝ) = 2.761370080160103797 by norm_num]
  exact MeasureScout.Enclosure.quotient_bounds.2

/-- The quantitative bound applies to every numerator. -/
theorem all_numerators :
    ∃ N : ℕ, 0 < N ∧ ∀ q : ℕ, N ≤ q → ∀ p : ℤ,
      |(∑' n : ℕ, 1 / (Nat.fib (n+1) : ℝ)) - (p:ℝ)/q| >
        1 / (q:ℝ)^(2761370080160103797 / 1000000000000000000 : ℝ) := by
  obtain ⟨N,hN⟩ := MeasureScout.Exact.bound _ MeasureScout.Enclosure.quotient_bounds.2
  refine ⟨N+1, Nat.succ_pos _, ?_⟩
  intro q hq p
  rw [← MeasureScout.xi_series, one_div, ← Real.rpow_neg (Nat.cast_nonneg q),
    show (2761370080160103797 / 1000000000000000000 : ℝ) = 2.761370080160103797 by norm_num]
  exact hN q (by omega) p

end ReciprocalDensity
