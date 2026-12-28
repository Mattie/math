module

public import ThreeWeight
public import ThreeExclusionEndpoint

@[expose] public section

set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long.Gap.Three
open Sparse

/-- Among full seven-row half chains beyond the exceptional layer, the first
layer with exactly three nonzero digits in the low block is 55. -/
theorem weight_three_minimum (limit : ℕ) :
    IsLeast {a : ℕ | 6 ≤ a ∧ ∃ e > limit, HalfChain a 6 a e ∧ (onesAt a e).card=3} 55 := by
  refine ⟨⟨by decide, three_positive limit⟩, ?_⟩
  rintro a ⟨ha, e, _, ch, hw⟩
  by_contra! bad
  obtain ⟨d,r,hd,hr,hx⟩ := support_three ha ch hw
  obtain ⟨u,v,t,h,Z,z,sq,rows⟩ := seven_reduce ha bad hd hr ch hx
  exact three_exclusion u v t h sq rows

#print axioms weight_three_minimum
end Erdos406Runs.Intervals.Long.Gap.Three
