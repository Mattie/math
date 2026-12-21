module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The positive answer to MathOverflow question 83550, with angles in radians. -/

namespace SquareSine

/-- For every real threshold, all sufficiently large natural numbers n satisfy
    n² |sin n| ≥ threshold. -/
public theorem limit :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * |Real.sin n|) Filter.atTop Filter.atTop := by
  sorry

end SquareSine
