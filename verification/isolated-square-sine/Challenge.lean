import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace SquareSine

theorem limit :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * |Real.sin n|) Filter.atTop Filter.atTop := by
  sorry

end SquareSine
