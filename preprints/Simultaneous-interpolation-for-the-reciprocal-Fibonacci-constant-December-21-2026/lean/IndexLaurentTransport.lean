module

public import IndexLaurentZero
public import IndexRankTest

@[expose] public section

noncomputable section
open LaurentPolynomial

namespace FibFrame
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Clearing a unit scalar commutes with the zero test on a two-by-two block. -/
theorem indexBlock_scale_zero_iff (M : Block S) (u : S) (hu : IsUnit u) :
    M.scale u = indexZeroBlock ↔ M = indexZeroBlock := by
  obtain ⟨v, rfl⟩ := hu
  constructor
  · intro h
    have H := congrArg (Block.scale (↑(v⁻¹) : S)) h
    cases M
    simpa only [Block.scale, indexZeroBlock, ← mul_assoc, Units.inv_mul, mul_zero,
      one_mul] using H
  · rintro rfl
    simp [Block.scale, indexZeroBlock]

/-- Transport a cleared Laurent path comparison to an arbitrary residue
ring. Only the two rank factors vanish, and the explicitly listed
normalization factors are required to be units. -/
theorem indexLaurentPath_residue
    (f : R →+* S) (α β δ : Rˣ) (x z : Sˣ) (r i j d : ℕ) (w : ℤ)
    (hz : orderOf z = 2*d) (ht : (α.map f) / (β.map f) = z ^ (-2 : ℤ))
    (hx : x ^ (2 : ℤ) = z ^ (-w))
    (ha : (2*(d : ℤ)) ∣ (6*w+2*i)) (hl : (2*(d : ℤ)) ∣ (8*w+2*j))
    (hstride : IsUnit (eval₂ f x (indexStrideDenLaurent α β δ r)))
    (hcross : IsUnit (eval₂ f x (indexCrossingDenLaurent α β δ r j)))
    (hidentity : (indexStrideManyLaurent α β δ r).scale
      (indexStrideDenLaurent α β δ r * indexCrossingDenLaurent α β δ r j) =
      indexCrossingLaurent α β δ r i j) :
    (indexStrideManyLaurent α β δ r).map (eval₂ f x) = indexZeroBlock := by
  have ha' := (indexFibUnit_rank_test (α.map f) (β.map f) (δ.map f) x z 6 i w d hz ht hx).mpr ha
  have hl' := (indexFibUnit_rank_test (α.map f) (β.map f) (δ.map f) x z 8 j w d hz ht hx).mpr hl
  have hc := indexCrossingLaurent_zero f α β δ x r i j ha' hl'
  have he := congrArg (Block.map (eval₂ f x)) hidentity
  rw [Block.map_scale, map_mul, hc] at he
  exact (indexBlock_scale_zero_iff _ _ (hstride.mul hcross)).mp he

end FibFrame
