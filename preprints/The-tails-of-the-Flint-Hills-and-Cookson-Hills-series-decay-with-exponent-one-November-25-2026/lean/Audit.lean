module

import SmallDivisors.Tail

open SmallDivisors

/- These examples instantiate the general declaration below, at, and above
divisor power one, all with a nonzero rational phase. -/

example : HasTwoSidedTail (sineTerm Real.pi (1 / 3) 2 (1 / 2)) (-1) := by
  have h := sine_hasTwoSidedTail_of_irrationalityExponent_eq_two irrational_pi
    SmallDivisors.pi_irrationalityExponent_eq_two (1 / 3) (s := 2) (t := 1 / 2)
    (by norm_num) (by norm_num)
  norm_num at h
  exact h

example : HasTwoSidedTail (sineTerm Real.pi (1 / 3) 2 1) (-1) := by
  have h := sine_hasTwoSidedTail_of_irrationalityExponent_eq_two irrational_pi
    SmallDivisors.pi_irrationalityExponent_eq_two (1 / 3) (s := 2) (t := 1)
    (by norm_num) (by norm_num)
  norm_num at h
  exact h

example : HasTwoSidedTail (sineTerm Real.pi (1 / 3) 3 2) (-1) := by
  have h := sine_hasTwoSidedTail_of_irrationalityExponent_eq_two irrational_pi
    SmallDivisors.pi_irrationalityExponent_eq_two (1 / 3) (s := 3) (t := 2)
    (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- A direct instance of the inclusive tail bound at the smallest cutoff. -/
example : 0 < ∑' k : ℕ, 1 / (((1 + k : ℕ) : ℝ) ^ 3 * Real.cos (1 + k : ℕ) ^ 2) := by
  obtain ⟨c, _, hc, _, h⟩ := cookson_hills_tail.2 1 zero_lt_one
  exact lt_of_lt_of_le (by simpa using hc) (h 1 Nat.one_pos).1

#print OAI.PiExponent.GoodRationalApproximations
#print OAI.PiExponent.ApproximationExponents
#print OAI.PiExponent.irrationalityExponent
#print OAI.PiExponent.EventualLowerBound
#print HasPowerLowerBound
#print HasTwoSidedTail
#print sineTerm
#check sine_hasTwoSidedTail_of_irrationalityExponent_eq_two
#check flint_hills_tail
#check cookson_hills_tail
#print axioms SmallDivisors.sine_hasTwoSidedTail_of_irrationalityExponent_eq_two
#print axioms SmallDivisors.flint_hills_tail
#print axioms SmallDivisors.cookson_hills_tail
#print axioms SmallDivisors.eventualLowerBound_of_frequent_exponent
#print axioms SmallDivisors.pi_irrationalityExponent_eq_two
#print axioms SmallDivisors.hasPowerLowerBound_inv_pi
