module

public import IndexRankTest
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section

namespace FibFrame

variable {S K : Type*} [CommRing S] [Field K]

/-- If the rank test fails after reduction to the residue field, the full
residue-ring Binet value is a unit. -/
theorem indexFibUnit_isUnit_of_rank
    (f : S →+* K) [IsLocalHom f]
    (α β δ x z : Sˣ) (i j w : ℤ) (d : ℕ)
    (hd : orderOf (z.map f.toMonoidHom) = 2*d)
    (ht : α / β = z ^ (-2 : ℤ)) (hx : x ^ (2 : ℤ) = z ^ (-w))
    (h : ¬ (2*(d : ℤ)) ∣ (i*w+2*j)) :
    IsUnit (indexFibUnit α β δ x i j) := by
  apply isUnit_of_map_unit f
  apply isUnit_iff_ne_zero.mpr
  have ht' := congrArg (Units.map f.toMonoidHom) ht
  have hx' := congrArg (Units.map f.toMonoidHom) hx
  simp only [map_div, map_zpow] at ht' hx'
  have hh := mt ((indexFibUnit_rank_test (α.map f.toMonoidHom) (β.map f.toMonoidHom) (δ.map f.toMonoidHom)
    (x.map f.toMonoidHom) (z.map f.toMonoidHom) i j w d hd ht' hx').mp) h
  convert hh using 1
  unfold indexFibUnit
  simp only [map_mul, map_sub, ← map_zpow, Units.coe_map, Units.coe_map_inv]
  rfl

end FibFrame
