module
import Solution

#check @PowerfulProgressions.radical_block
#print axioms PowerfulProgressions.radical_block
#check @PowerfulProgressions.weighted_spacing
#print axioms PowerfulProgressions.weighted_spacing
#check @PowerfulProgressions.spacing_lower
#print axioms PowerfulProgressions.spacing_lower
#check @PowerfulProgressions.spacing_upper
#print axioms PowerfulProgressions.spacing_upper
#check @PowerfulProgressions.spacing_exact
#print axioms PowerfulProgressions.spacing_exact

open PowerfulProgressions

example : Admissible 4 (4 / 5) := by
  convert spacing_upper (k := 4) (by decide) using 1
  norm_num

example : ¬ Block 4 8 1 := by
  intro h
  exact (by decide : ¬ (5:ℕ)^2 ∣ 8+2*1) (h 2 (by decide) 5 (by decide) (by decide))

example (h : MarkedBound 5) : IsLeast {θ | Admissible 5 θ} (6/7) := by
  convert spacing_exact (k := 5) (by decide) h using 1
  norm_num

#check @PowerfulProgressions.marked_of_abc
#print axioms PowerfulProgressions.marked_of_abc
#check @PowerfulProgressions.lower_of_abc
#print axioms PowerfulProgressions.lower_of_abc
#check @PowerfulProgressions.spacing_of_abc
#print axioms PowerfulProgressions.spacing_of_abc

example (h : ClassicalABC) : IsLeast {θ | Admissible 4 θ} (4/5) := by
  convert spacing_of_abc (k := 4) (by decide) h using 1
  norm_num
