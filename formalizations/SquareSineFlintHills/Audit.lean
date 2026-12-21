module

import Solution

example : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * |Real.sin n|)
    Filter.atTop Filter.atTop := SquareSine.limit

#print axioms SquareSine.limit
