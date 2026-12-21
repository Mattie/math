module

public import Mass

@[expose] public section

namespace FibonacciMass
open FibonacciSpacing.Numeric FibonacciSpacing

theorem Row.simpson (r : Row) :
    ((r.base + r.bonus : ℚ) : ℝ) =
      (rho:ℝ)/((r.center:ℝ)^2*(r.mode.factor:ℝ)) *
        ((area (sample 0) (r.widthAt 0) (r.mode.sign:ℝ) +
        4 * area (sample (1/2)) (r.widthAt (1/2)) (r.mode.sign:ℝ) +
        area (sample 1) (r.widthAt 1) (r.mode.sign:ℝ))/6) := by
  have ht : sample (1/2) = ((f:ℝ)+(g:ℝ))/2 := by unfold sample; ring
  have hw : r.widthAt (1/2) = ((r.y:ℝ)+(r.Y:ℝ))/2 := by unfold Row.widthAt; ring
  rw [ht, hw]
  simp only [sample, Row.widthAt, sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add]
  rw [mean_gain]
  unfold Row.base Row.bonus
  push_cast
  ring

end FibonacciMass
