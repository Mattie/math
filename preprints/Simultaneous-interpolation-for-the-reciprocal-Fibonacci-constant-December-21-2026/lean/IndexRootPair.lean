module

public import IndexRootLocal
public import IndexCrossingFamilies
public import IndexGateTail

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciSpacing
namespace FibFrame

inductive IndexPairWitness (d : ℕ) (w : ℤ) (r : ℕ) : Prop where
  | first (i j : ℕ) (hi : 1 ≤ i ∧ i ≤ 12 ∧ i ≤ 12*r)
      (hj : 2 ≤ j ∧ j ≤ 16*r+1 ∧ 16*r ≤ j+14)
      (hia : (i:ℤ) = d-3*w) (hja : (j:ℤ) = 2*d-4*w)
  | third (i j : ℕ) (hi : 1 ≤ i ∧ i ≤ 12 ∧ i ≤ 12*r)
      (hj : 2 ≤ j ∧ j ≤ 16*r+1 ∧ 16*r ≤ j+14)
      (hia : (i:ℤ) = 4*d-3*w) (hja : (j:ℤ) = 6*d-4*w) (hw : w%2=1)
  | fourth (i j : ℕ) (hi : 1 ≤ i ∧ i ≤ 12*r ∧ 12*r ≤ i+11)
      (hj : 2 ≤ j ∧ j ≤ 17 ∧ j ≤ 16*r+1)
      (hia : (i:ℤ) = 4*d-3*w) (hja : (j:ℤ) = 5*d-4*w)
  | fifth (D J H : ℕ) (hD : D ≤ 2*r ∧ 2*r ≤ D+1)
      (hJ : 2 ≤ J ∧ J ≤ 17 ∧ (J:ℤ) = 8*D-d)
      (hH : D=2*H+20 ∨ D=2*H+21) (hw : w=2*d-2*D)

variable {R S : Type*} [CommRing R] [CommRing S]

def indexGateProduct (f : Packed.O →+* R) (x : R) (r : ℕ) : Block R :=
  indexBlockProduct (fun k => Packed.primitiveMatrix.map
    (eval₂RingHom f (f Gates.t ^ k * x))) r

theorem indexGateProduct_map (f : Packed.O →+* R) (g : R →+* S) (x : R) (r : ℕ) :
    (indexGateProduct f x r).map g = indexGateProduct (g.comp f) (g x) r := by
  induction r with
  | zero => rw [indexGateProduct,indexBlockProduct,Block.map_eye]; rfl
  | succ r ih =>
    unfold indexGateProduct at ih ⊢
    rw [indexBlockProduct,indexBlockProduct,Block.map_mul,ih,Block.map_map]
    congr 1
    congr 1
    apply RingHom.ext
    intro P
    change g (P.eval₂ f (f Gates.t ^ r * x)) =
      P.eval₂ (g.comp f) (g (f Gates.t) ^ r * g x)
    rw [hom_eval₂,map_mul,map_pow]

theorem indexGateProduct_shift (f : Packed.O →+* R) (hf : IsUnit (f 5)) (x : Rˣ) (r : ℕ) :
    indexGateProduct f x r =
    indexBlockProduct (fun k => Packed.primitiveMatrix.map
      (eval₂RingHom f (indexShift (indexAlphaCoeff.map (indexCoeffMap f hf).toMonoidHom) x k:R))) r := by
  unfold indexGateProduct
  congr 1
  funext k
  simp only [indexShift,Units.val_mul,Units.val_pow_eq_pow_val,Units.val_neg,
    Gates.t,map_neg,map_pow]
  rw [show ((indexAlphaCoeff.map (indexCoeffMap f hf).toMonoidHom : Rˣ) : R) = f Packed.alpha from indexCoeffMap_alpha f hf]

theorem indexGatePair {K : Type*} [Field K]
    (f : Packed.O →+* R) (hf : IsUnit (f 5)) (g : R →+* K) [IsLocalHom g]
    (x z : Rˣ) (d r : ℕ) (w : ℤ) (hd : 100 ≤ d) (hp : IndexPairWitness d w r)
    (hz : orderOf z = 2*d) (hz' : orderOf (z.map g.toMonoidHom) = 2*d)
    (hzd : z^d = -1) (hq : f Packed.q = (z:R)^2) (hx : x^(2:ℤ) = z^(-w))
    (h14 : IsUnit (14:R)) :
    indexGateProduct f x r = indexZeroBlock := by
  rw [indexGateProduct_shift f hf x r]
  cases hp with
  | first i j hi hj hia hja =>
    exact indexPrimitiveFirstPair f hf g x z d r i j w hd hi hj hia hja hz hz' hzd hq hx
  | third i j hi hj hia hja hw =>
    exact indexPrimitiveThirdPair f hf g x z d r i j w hd hi hj hia hja hw hz hz' hzd hq hx
  | fourth i j hi hj hia hja =>
    exact indexPrimitiveFourthPair f hf g x z d r i j w hd hi hj hia hja hz hz' hzd hq hx
  | fifth D J H hD hJ hH hw =>
    exact indexPrimitiveDoublePair f hf g x z d r D J H w hd hD hJ hH hw hz hz' hzd hq hx h14

theorem indexRootPair_zero {p e d : ℕ} (h : IndexRootParameters p e d)
    (w : ℤ) (s : Bool) (r : ℕ) (hd : 100 ≤ d) (hp : IndexPairWitness d w r) :
    indexGateProduct (indexRootReduce p e d) (indexRootPoint p e d w s) r = indexZeroBlock := by
  let T := IndexRootRing p e d
  let f := indexRootReduce p e d
  let x := indexRootPoint p e d w s
  let z := indexRootZ p e d
  let B := indexGateProduct f x r
  have hl (S : Type) [CommRing S] [IsLocalRing S] (g : T →+* S) :
      B.map g = indexZeroBlock := by
    rw [show B = indexGateProduct f x r from rfl,indexGateProduct_map]
    let R := IsLocalRing.ResidueField S
    let res : S →+* R := IsLocalRing.residue S
    let gx := x.map g.toMonoidHom
    let gz := z.map g.toMonoidHom
    have hg5 : IsUnit ((g.comp f) 5) := by
      change IsUnit (g (f 5))
      rw [map_ofNat,map_ofNat]
      exact indexRoot_map_unit h g h.prime_five
    apply indexGatePair (g.comp f) hg5 res gx gz d r w hd hp
    · exact indexRoot_order_map h g
    · exact indexRoot_order_map h (res.comp g)
    · rw [show gz = z.map g.toMonoidHom from rfl,← map_pow,h.z_neg]
      apply Units.ext
      simp
    · change g (f Packed.q) = (g (z:T))^2
      rw [h.z_coeff,map_pow]
    · change (x.map g.toMonoidHom)^(2:ℤ) = (z.map g.toMonoidHom)^(-w)
      rw [← map_zpow,← map_zpow,indexRootPoint_sq]
    · exact indexRoot_map_unit h g h.prime_fourteen
  change B = indexZeroBlock
  apply Block.ext_parts
  · exact indexEqZero_of_locals B.a (fun S _ _ g => congrArg Block.a (hl S g))
  · exact indexEqZero_of_locals B.b (fun S _ _ g => congrArg Block.b (hl S g))
  · exact indexEqZero_of_locals B.c (fun S _ _ g => congrArg Block.c (hl S g))
  · exact indexEqZero_of_locals B.d (fun S _ _ g => congrArg Block.d (hl S g))

end FibFrame
