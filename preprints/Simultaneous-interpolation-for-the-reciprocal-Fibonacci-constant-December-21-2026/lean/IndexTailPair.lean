module

public import IndexHalfGeometry

@[expose] public section

noncomputable section
open Polynomial FibonacciSpacing FibonacciMass
namespace FibFrame

theorem indexTail_primitive_pair {S E : Type*} [CommRing S] [Field E]
    (f : Packed.O →+* S) (hf : IsUnit (f 5)) (g : S →+* E) [IsLocalHom g]
    (x z : Sˣ) (d r i j : ℕ) (w : ℤ) (hd : 100 ≤ d)
    (hi : 1 ≤ i ∧ i ≤ 12 ∧ i ≤ 12*r)
    (hj : 2 ≤ j ∧ j ≤ 16*r+1 ∧ 16*r ≤ j+14)
    (hia : (i : ℤ) = 2*d-3*w) (hja : (j : ℤ) = 3*d-4*w)
    (hz : orderOf z = 2*d) (hz' : orderOf (z.map g.toMonoidHom) = 2*d)
    (hzd : z^d = (-1 : Sˣ)) (hq : f Packed.q = (z : S)^2) (hx : x^(2 : ℤ) = z^(-w)) :
    let α := indexAlphaCoeff.map (indexCoeffMap f hf).toMonoidHom
    indexBlockProduct (fun k =>
      Packed.primitiveMatrix.map (eval₂RingHom f (indexShift α x k : S))) r = indexZeroBlock := by
  apply indexPrimitiveCrossing f hf g x z d r i j w ⟨hi.1,hi.2.2⟩ ⟨hj.1,hj.2.1⟩
    hz hz' hzd hq hx
  · exact ⟨2,by omega⟩
  · exact ⟨3,by omega⟩
  · intro u h₁ h₂
    apply indexNoRankBetween d 2 _ (by omega) <;> omega
  · intro u h₁ h₂
    apply indexNoRankBetween d 2 _ (by omega) <;> omega
  · intro k hk
    exact indexGExclusions (by omega) (Or.inl ⟨by omega,by omega⟩)

theorem indexTail_rootPair_zero {p e d : ℕ} (h : IndexRootParameters p e d)
    (w : ℤ) (s : Bool) (r i j : ℕ) (hd : 100 ≤ d)
    (hi : 1 ≤ i ∧ i ≤ 12 ∧ i ≤ 12*r)
    (hj : 2 ≤ j ∧ j ≤ 16*r+1 ∧ 16*r ≤ j+14)
    (hia : (i:ℤ)=2*d-3*w) (hja : (j:ℤ)=3*d-4*w) :
    indexGateProduct (indexRootReduce p e d) (indexRootPoint p e d w s) r = indexZeroBlock := by
  let T := IndexRootRing p e d
  let f := indexRootReduce p e d
  let x := indexRootPoint p e d w s
  let z := indexRootZ p e d
  let B := indexGateProduct f x r
  have hl (S : Type) [CommRing S] [IsLocalRing S] (g : T →+* S) :
      B.map g = indexZeroBlock := by
    rw [show B = indexGateProduct f x r from rfl,indexGateProduct_map]
    let res := IsLocalRing.residue S
    let gx := x.map g.toMonoidHom
    let gz := z.map g.toMonoidHom
    have hg5 : IsUnit ((g.comp f) 5) := by
      change IsUnit (g (f 5))
      rw [map_ofNat,map_ofNat]
      exact indexRoot_map_unit h g h.prime_five
    rw [show g x = (gx : S) from rfl,indexGateProduct_shift (g.comp f) hg5 gx r]
    apply indexTail_primitive_pair (g.comp f) hg5 res gx gz d r i j w hd hi hj hia hja
    · exact indexRoot_order_map h g
    · exact indexRoot_order_map h (res.comp g)
    · rw [show gz = z.map g.toMonoidHom from rfl,← map_pow,h.z_neg]
      apply Units.ext
      simp
    · change g (f Packed.q) = (g (z:T))^2
      rw [h.z_coeff,map_pow]
    · change (x.map g.toMonoidHom)^(2:ℤ) = (z.map g.toMonoidHom)^(-w)
      rw [← map_zpow,← map_zpow,indexRootPoint_sq]
  change B = indexZeroBlock
  apply Block.ext_parts
  · exact indexEqZero_of_locals B.a (fun S _ _ g => congrArg Block.a (hl S g))
  · exact indexEqZero_of_locals B.b (fun S _ _ g => congrArg Block.b (hl S g))
  · exact indexEqZero_of_locals B.c (fun S _ _ g => congrArg Block.c (hl S g))
  · exact indexEqZero_of_locals B.d (fun S _ _ g => congrArg Block.d (hl S g))

/-- An interval containing `d/3` and `3d/8` gives a zero product,
including the integer phases omitted by the earlier outer argument. -/
theorem indexTail_first_pair_zero {p e d : ℕ} (h : IndexRootParameters p e d)
    (hd : 400 < d) (w : ℤ) (s : Bool) (H : ℕ)
    (hLo : 12*w+24 ≤ 8*(d:ℤ)) (hHi : 9*(d:ℤ)+24 ≤ 12*(w+4*(H:ℤ))) :
    indexGateProduct (indexRootReduce p e d) (indexRootPoint p e d w s) H = indexZeroBlock := by
  let K := (2*(d:ℤ)-3*w-1)/12
  have hK : 0 ≤ K := by dsimp [K]; omega
  let k := K.toNat
  have hk : (k:ℤ)=K := Int.toNat_of_nonneg hK
  let W := w+4*(k:ℤ)
  let i := (2*(d:ℤ)-3*W).toNat
  let j := (3*(d:ℤ)-4*W).toNat
  have hI : 1 ≤ 2*(d:ℤ)-3*W ∧ 2*(d:ℤ)-3*W ≤ 12 := by dsimp [W,K] at *; omega
  have hJ : 2 ≤ 3*(d:ℤ)-4*W := by omega
  have hia : (i:ℤ)=2*d-3*W := Int.toNat_of_nonneg (by omega)
  have hja : (j:ℤ)=3*d-4*W := Int.toNat_of_nonneg (by omega)
  let r := (j+14)/16
  have hlen : k+r ≤ H := by dsimp [W,r] at *; omega
  have hZ := indexTail_rootPair_zero h W s r i j (by omega)
    (by dsimp [r]; omega) (by dsimp [r]; omega) hia hja
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hlen
  rw [hl,indexRootProduct_add h,indexRootProduct_add h w s k r]
  rw [show w+4*(k:ℤ)=W from rfl,hZ,indexBlock_zero_mul,indexBlock_mul_zero]

namespace Gates

def indexTailSixSplit (d : ℕ) (w : ℤ) : ℕ := ((12*(d:ℤ)-12*w+47)/48).toNat

theorem indexTailSix_split_last {p e d : ℕ} (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (hw : w%4=0) (hHi : 12*w+24 ≤ 9*(d:ℤ)) :
    let m := indexTailSixSplit d w
    let H := height (IndexFamily.fourth.negCell d w).1 (IndexFamily.fourth.negCell d w).2
    9*(d:ℤ)+24 ≤ 12*(w+4*(m:ℤ)) ∧ m ≤ H ∧
      (indexTail false m (H-m)).map (indexEval p e d (w,true)) = indexZeroBlock := by
  dsimp only
  let f := IndexFamily.fourth
  let H := height (f.negCell d w).1 (f.negCell d w).2
  let m := indexTailSixSplit d w
  have hParity : f.parity w := hw
  have hR : 12*w < f.right*d := by dsimp [f,IndexFamily.right]; omega
  have hS := indexSpan_height (f.negCell d w)
  rw [indexSpan_negCell f d w hR hParity] at hS
  change 48*((H:ℤ)-2) ≤ 16*(d:ℤ)-12*w ∧ 16*(d:ℤ)-12*w < 48*((H:ℤ)-1) at hS
  have hm' : (m:ℤ)=(12*(d:ℤ)-12*w+47)/48 := by dsimp [m,indexTailSixSplit]; omega
  have hm : m ≤ H := by omega
  refine ⟨by omega,hm,?_⟩
  let W := w+4*(m:ℤ)
  have hP : f.parity W := (f.parity_shift w (m:ℤ)).mpr hParity
  obtain ⟨k,r,hkr,hPair⟩ := f.contains_pair d (H-m) W (by omega)
    (by dsimp [W,f,IndexFamily.left]; omega) (by dsimp [W,f,IndexFamily.right]; omega) hP
  exact indexTail_root_zero h (by omega) (w,true) false m (H-m) k r hkr hPair

end Gates
end FibFrame
