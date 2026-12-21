module

public import IndexPrimitiveCrossing

@[expose] public section

noncomputable section
open Polynomial
namespace FibFrame

theorem indexGExclusions {d w : ℤ} (hd : 10 < d)
    (hr : (0 < w ∧ w+5 < d) ∨ (d < w ∧ w+5 < 2*d)) :
    (¬ (2*d) ∣ (-2*w-2)) ∧ (¬ (2*d) ∣ (-2*w-6)) ∧
      (¬ (2*d) ∣ (-w-(d+2))) ∧ (¬ (2*d) ∣ (-w-(d+4))) := by
  rcases hr with h | h
  · refine ⟨?_,?_,?_,?_⟩
    · apply indexNoRankBetween d (-1) _ (by omega) <;> omega
    · apply indexNoRankBetween d (-1) _ (by omega) <;> omega
    · apply indexNoRankBetween d (-1) _ (by omega) <;> omega
    · apply indexNoRankBetween d (-1) _ (by omega) <;> omega
  · refine ⟨?_,?_,?_,?_⟩
    · apply indexNoRankBetween d (-2) _ (by omega) <;> omega
    · apply indexNoRankBetween d (-2) _ (by omega) <;> omega
    · apply indexNoRankBetween d (-2) _ (by omega) <;> omega
    · apply indexNoRankBetween d (-2) _ (by omega) <;> omega

variable {S E : Type*} [CommRing S] [Field E]

/-- The first two crossing families, with u=d/6 and v=d/4. The integer w
is twice the starting label and can be either even or odd. -/
theorem indexPrimitiveFirstPair
    (f : Packed.O →+* S) (hf : IsUnit (f 5)) (g : S →+* E) [IsLocalHom g]
    (x z : Sˣ) (d r i j : ℕ) (w : ℤ)
    (hd : 100 ≤ d)
    (hi : 1 ≤ i ∧ i ≤ 12 ∧ i ≤ 12*r)
    (hj : 2 ≤ j ∧ j ≤ 16*r+1 ∧ 16*r ≤ j+14)
    (hia : (i : ℤ) = d-3*w) (hja : (j : ℤ) = 2*d-4*w)
    (hz : orderOf z = 2*d) (hz' : orderOf (z.map g.toMonoidHom) = 2*d)
    (hzd : z^d = (-1 : Sˣ)) (hq : f Packed.q = (z : S)^2) (hx : x^(2 : ℤ) = z^(-w)) :
    let α := indexAlphaCoeff.map (indexCoeffMap f hf).toMonoidHom
    indexBlockProduct (fun k =>
      Packed.primitiveMatrix.map (eval₂RingHom f (indexShift α x k : S))) r = indexZeroBlock := by
  apply indexPrimitiveCrossing f hf g x z d r i j w ⟨hi.1,hi.2.2⟩ ⟨hj.1,hj.2.1⟩
    hz hz' hzd hq hx
  · exact ⟨1,by omega⟩
  · exact ⟨2,by omega⟩
  · intro u h₁ h₂
    apply indexFirstCrossing_stride_range d w r u <;> omega
  · intro u h₁ h₂
    apply indexFirstCrossing_height_range d w r j u <;> omega
  · intro k hk
    exact indexGExclusions (by omega) (Or.inl ⟨by omega,by omega⟩)

/-- The third crossing family, with u=2d/3 and v=3d/4 and odd doubled
starting label. Every slope-seven offset keeps odd doubled index. -/
theorem indexPrimitiveThirdPair
    (f : Packed.O →+* S) (hf : IsUnit (f 5)) (g : S →+* E) [IsLocalHom g]
    (x z : Sˣ) (d r i j : ℕ) (w : ℤ)
    (hd : 100 ≤ d)
    (hi : 1 ≤ i ∧ i ≤ 12 ∧ i ≤ 12*r)
    (hj : 2 ≤ j ∧ j ≤ 16*r+1 ∧ 16*r ≤ j+14)
    (hia : (i : ℤ) = 4*d-3*w) (hja : (j : ℤ) = 6*d-4*w) (hw : w%2=1)
    (hz : orderOf z = 2*d) (hz' : orderOf (z.map g.toMonoidHom) = 2*d)
    (hzd : z^d = (-1 : Sˣ)) (hq : f Packed.q = (z : S)^2) (hx : x^(2 : ℤ) = z^(-w)) :
    let α := indexAlphaCoeff.map (indexCoeffMap f hf).toMonoidHom
    indexBlockProduct (fun k =>
      Packed.primitiveMatrix.map (eval₂RingHom f (indexShift α x k : S))) r = indexZeroBlock := by
  apply indexPrimitiveCrossing f hf g x z d r i j w ⟨hi.1,hi.2.2⟩ ⟨hj.1,hj.2.1⟩
    hz hz' hzd hq hx
  · exact ⟨4,by omega⟩
  · exact ⟨6,by omega⟩
  · exact fun u _ _ => indexNoRankOdd d w u hw
  · exact fun u _ _ => indexNoRankOdd d w u hw
  · intro k hk
    exact indexGExclusions (by omega) (Or.inr ⟨by omega,by omega⟩)

/-- The fourth crossing family reverses the order of the two zero
factors: u=5d/8 (slope eight), v=2d/3 (slope six). -/
theorem indexPrimitiveFourthPair
    (f : Packed.O →+* S) (hf : IsUnit (f 5)) (g : S →+* E) [IsLocalHom g]
    (x z : Sˣ) (d r i j : ℕ) (w : ℤ)
    (hd : 100 ≤ d)
    (hi : 1 ≤ i ∧ i ≤ 12*r ∧ 12*r ≤ i+11)
    (hj : 2 ≤ j ∧ j ≤ 17 ∧ j ≤ 16*r+1)
    (hia : (i : ℤ) = 4*d-3*w) (hja : (j : ℤ) = 5*d-4*w)
    (hz : orderOf z = 2*d) (hz' : orderOf (z.map g.toMonoidHom) = 2*d)
    (hzd : z^d = (-1 : Sˣ)) (hq : f Packed.q = (z : S)^2) (hx : x^(2 : ℤ) = z^(-w)) :
    let α := indexAlphaCoeff.map (indexCoeffMap f hf).toMonoidHom
    indexBlockProduct (fun k =>
      Packed.primitiveMatrix.map (eval₂RingHom f (indexShift α x k : S))) r = indexZeroBlock := by
  apply indexPrimitiveCrossing f hf g x z d r i j w ⟨hi.1,hi.2.1⟩ ⟨hj.1,hj.2.2⟩
    hz hz' hzd hq hx
  · exact ⟨4,by omega⟩
  · exact ⟨5,by omega⟩
  · intro u h₁ h₂
    apply indexNoRankBetween d 4 _ (by omega) <;> omega
  · intro u h₁ h₂
    apply indexNoRankBetween d 4 _ (by omega) <;> omega
  · intro k hk
    exact indexGExclusions (by omega) (Or.inr ⟨by omega,by omega⟩)

end FibFrame
