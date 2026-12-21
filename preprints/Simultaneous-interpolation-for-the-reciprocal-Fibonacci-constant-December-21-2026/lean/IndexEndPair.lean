module

public import IndexEndDef
public import IndexTailPair

@[expose] public section

noncomputable section
open Polynomial FibonacciSpacing FibonacciMass
namespace FibFrame

theorem indexEnd_primitive_pair {S E : Type*} [CommRing S] [Field E]
    (f : Packed.O →+* S) (hf : IsUnit (f 5)) (g : S →+* E) [IsLocalHom g]
    (x z : Sˣ) (d r i j : ℕ) (w : ℤ) (hd : 100 ≤ d)
    (hi : 1 ≤ i ∧ i ≤ 12*r ∧ 12*r ≤ i+11)
    (hj : 2 ≤ j ∧ j ≤ 17 ∧ j ≤ 16*r+1)
    (hia : (i : ℤ) = 5*d-3*w) (hja : (j : ℤ) = 6*d-4*w)
    (hz : orderOf z = 2*d) (hz' : orderOf (z.map g.toMonoidHom) = 2*d)
    (hzd : z^d = (-1 : Sˣ)) (hq : f Packed.q = (z : S)^2) (hx : x^(2 : ℤ) = z^(-w)) :
    let α := indexAlphaCoeff.map (indexCoeffMap f hf).toMonoidHom
    indexBlockProduct (fun k =>
      Packed.primitiveMatrix.map (eval₂RingHom f (indexShift α x k : S))) r = indexZeroBlock := by
  apply indexPrimitiveCrossing f hf g x z d r i j w ⟨hi.1,hi.2.1⟩ ⟨hj.1,hj.2.2⟩
    hz hz' hzd hq hx
  · exact ⟨5,by omega⟩
  · exact ⟨6,by omega⟩
  · intro u h₁ h₂
    apply indexNoRankBetween d 5 _ (by omega) <;> omega
  · intro u h₁ h₂
    apply indexNoRankBetween d 5 _ (by omega) <;> omega
  · intro k hk
    exact indexGExclusions (by omega) (Or.inr ⟨by omega,by omega⟩)

theorem indexEnd_rootPair_zero {p e d : ℕ} (h : IndexRootParameters p e d)
    (w : ℤ) (s : Bool) (r i j : ℕ) (hd : 100 ≤ d)
    (hi : 1 ≤ i ∧ i ≤ 12*r ∧ 12*r ≤ i+11)
    (hj : 2 ≤ j ∧ j ≤ 17 ∧ j ≤ 16*r+1)
    (hia : (i:ℤ)=5*d-3*w) (hja : (j:ℤ)=6*d-4*w) :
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
    apply indexEnd_primitive_pair (g.comp f) hg5 res gx gz d r i j w hd hi hj hia hja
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

def indexEndSix (late : Bool) : ℤ := if late then 5 else 4
def indexEndEight (late : Bool) : ℤ := if late then 6 else 5

theorem indexEnd_pair_cover (late : Bool) {p e d : ℕ} (h : IndexRootParameters p e d)
    (hd : 400 < d) (w : ℤ) (s : Bool) (H : ℕ)
    (hLo : 12*w+24 ≤ (if late then (18:ℤ) else 15)*d)
    (hHi : (if late then (20:ℤ) else 16)*d+24 ≤ 12*(w+4*(H:ℤ))) :
    indexGateProduct (indexRootReduce p e d) (indexRootPoint p e d w s) H = indexZeroBlock := by
  let K := (indexEndEight late*(d:ℤ)-4*w-2)/16
  have hK : 0 ≤ K := by cases late <;> simp [K,indexEndEight] at hLo ⊢ <;> omega
  let k := K.toNat
  have hk : (k:ℤ)=K := Int.toNat_of_nonneg hK
  let W := w+4*(k:ℤ)
  let I := indexEndSix late*(d:ℤ)-3*W
  let J := indexEndEight late*(d:ℤ)-4*W
  have hJ : 2 ≤ J ∧ J ≤ 17 := by dsimp [J,W,K] at *; omega
  have hI : 1 ≤ I := by cases late <;> simp [I,J,indexEndSix,indexEndEight] at hJ ⊢ <;> omega
  let i := I.toNat
  let j := J.toNat
  have hia : (i:ℤ)=I := Int.toNat_of_nonneg (by omega)
  have hja : (j:ℤ)=J := Int.toNat_of_nonneg (by omega)
  let r := (i+11)/12
  have hlen : k+r ≤ H := by
    cases late <;> simp [r,I,W,indexEndSix] at hia hHi ⊢ <;> omega
  have hi : 1 ≤ i ∧ i ≤ 12*r ∧ 12*r ≤ i+11 := by dsimp [r]; omega
  have hj : 2 ≤ j ∧ j ≤ 17 ∧ j ≤ 16*r+1 := by
    cases late <;> simp [I,J,indexEndSix,indexEndEight] at hia hja <;> dsimp [r] <;> omega
  cases late
  · have wa : (i:ℤ)=4*d-3*W := by simpa [I,indexEndSix] using hia
    have wb : (j:ℤ)=5*d-4*W := by simpa [J,indexEndEight] using hja
    exact indexRootProduct_slice h (by omega) w s k r H hlen (.fourth i j hi hj wa wb)
  · have wa : (i:ℤ)=5*d-3*W := by simpa [I,indexEndSix] using hia
    have wb : (j:ℤ)=6*d-4*W := by simpa [J,indexEndEight] using hja
    have hZ := indexEnd_rootPair_zero h W s r i j (by omega) hi hj wa wb
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hlen
    rw [hl,indexRootProduct_add h,indexRootProduct_add h w s k r]
    rw [show w+4*(k:ℤ)=W from rfl,hZ,indexBlock_zero_mul,indexBlock_mul_zero]

end FibFrame
