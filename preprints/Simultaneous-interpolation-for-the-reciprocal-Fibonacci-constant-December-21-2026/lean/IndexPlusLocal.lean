module

public import IndexCrossCredit

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial
namespace FibFrame

def indexPlusLeftLayer (upper : Bool) : ℤ := if upper then 5 else 2
def indexPlusRightLayer (upper : Bool) : ℤ := if upper then 7 else 3

def indexPlusLeft (upper : Bool) : ℤ := 4 * indexPlusLeftLayer upper
def indexPlusRight (upper : Bool) : ℤ := 3 * indexPlusRightLayer upper

/-- The label is doubled, so the slope-seven rank tests see an odd index. -/
structure IndexPlusWitness (upper : Bool) (d : ℕ) (w : ℤ) (r : ℕ) : Prop where
  offsets : ∃ i j : ℕ,
    (1 ≤ i ∧ i ≤ 12 ∧ i ≤ 12*r) ∧
    (2 ≤ j ∧ j ≤ 16*r+1 ∧ 16*r ≤ j+14) ∧
    (i:ℤ) = indexPlusLeftLayer upper*d-3*w ∧
    (j:ℤ) = indexPlusRightLayer upper*d-4*w
  odd : w%2=1

theorem indexPlus_contains_pair (upper : Bool) (d H : ℕ) (w : ℤ) (hd : 200 ≤ d)
    (hl : 12*w+24 ≤ indexPlusLeft upper*d)
    (hr : indexPlusRight upper*d+24 ≤ 12*(w+4*(H:ℤ)))
    (hw : w%2=1) :
    ∃ k r : ℕ, k+r ≤ H ∧ IndexPlusWitness upper d (w+4*(k:ℤ)) r := by
  let K := (indexPlusLeftLayer upper*(d:ℤ)-3*w-1)/12
  have hK : 0 ≤ K := by
    cases upper <;> simp [K,indexPlusLeft,indexPlusLeftLayer] at hl ⊢ <;> omega
  let k := K.toNat
  have hk : (k:ℤ)=K := Int.toNat_of_nonneg hK
  let W := w+4*(k:ℤ)
  let I := indexPlusLeftLayer upper*(d:ℤ)-3*W
  let J := indexPlusRightLayer upper*(d:ℤ)-4*W
  have hI : 1 ≤ I ∧ I ≤ 12 := by dsimp [I,W,K] at *; omega
  have hJ : 2 ≤ J := by
    cases upper <;> simp [I,J,indexPlusLeftLayer,indexPlusRightLayer] at hI ⊢ <;> omega
  let i := I.toNat
  let j := J.toNat
  have hia : (i:ℤ)=I := Int.toNat_of_nonneg (by omega)
  have hja : (j:ℤ)=J := Int.toNat_of_nonneg (by omega)
  let r := (j+14)/16
  have hlen : k+r ≤ H := by
    cases upper <;> simp [indexPlusRight,indexPlusRightLayer,J,W,r] at hr hja ⊢ <;> omega
  refine ⟨k,r,hlen,⟨⟨i,j,⟨by omega,by omega,?_⟩,⟨by omega,?_,?_⟩,hia,hja⟩,by omega⟩⟩ <;>
    dsimp only [r] <;> omega

theorem indexGatePlusPair {R K : Type*} [CommRing R] [Field K]
    (f : Packed.O →+* R) (hf : IsUnit (f 5)) (g : R →+* K) [IsLocalHom g]
    (x z : Rˣ) (upper : Bool) (d r : ℕ) (w : ℤ) (hd : 200 ≤ d)
    (hp : IndexPlusWitness upper d w r)
    (hz : orderOf z = 2*d) (hz' : orderOf (z.map g.toMonoidHom) = 2*d)
    (hzd : z^d = -1) (hq : f Packed.q = (z:R)^2) (hx : x^(2:ℤ) = z^(-w)) :
    indexGateProduct f x r = indexZeroBlock := by
  obtain ⟨⟨i,j,hi,hj,hia,hja⟩,hw⟩ := hp
  rw [indexGateProduct_shift f hf x r]
  apply indexPrimitiveCrossing f hf g x z d r i j w ⟨hi.1,hi.2.2⟩ ⟨hj.1,hj.2.1⟩ hz hz' hzd hq hx
  · exact ⟨indexPlusLeftLayer upper,by linear_combination 2*hia⟩
  · exact ⟨indexPlusRightLayer upper,by linear_combination 2*hja⟩
  · exact fun u _ _ => indexNoRankOdd d w u hw
  · exact fun u _ _ => indexNoRankOdd d w u hw
  · intro k hk
    apply indexGExclusions (by omega)
    cases upper <;> simp [indexPlusLeftLayer,indexPlusRightLayer] at hia hja
    · exact Or.inl ⟨by omega,by omega⟩
    · exact Or.inr ⟨by omega,by omega⟩

theorem indexRootPlusPair_zero {p e d : ℕ} (h : IndexRootParameters p e d)
    (upper : Bool) (w : ℤ) (s : Bool) (r : ℕ) (hd : 200 ≤ d)
    (hp : IndexPlusWitness upper d w r) :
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
    apply indexGatePlusPair (g.comp f) hg5 res gx gz upper d r w hd hp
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

theorem indexRootPlus_slice {p e d : ℕ} (h : IndexRootParameters p e d) (hd : 200 ≤ d)
    (upper : Bool) (w : ℤ) (s : Bool) (k r H : ℕ) (hle : k+r ≤ H)
    (hPair : IndexPlusWitness upper d (w+4*(k:ℤ)) r) :
    indexGateProduct (indexRootReduce p e d) (indexRootPoint p e d w s) H = indexZeroBlock := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [indexRootProduct_add h,indexRootProduct_add h w s k r,
    indexRootPlusPair_zero h upper _ s r hd hPair,indexBlock_zero_mul,indexBlock_mul_zero]

end FibFrame
