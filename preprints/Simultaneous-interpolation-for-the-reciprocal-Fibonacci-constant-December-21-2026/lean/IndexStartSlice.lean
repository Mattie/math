module

public import IndexStartPrimitive
public import IndexRootSlice

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciSpacing
namespace FibFrame

theorem indexStart_rootPair_zero {p e d : ℕ} (h : IndexRootParameters p e d)
    (w : ℤ) (s : Bool) (r D : ℕ) (hd : 100 ≤ d) (hD : D=1 ∨ D=2)
    (hw : w=2*d-2*D) (hr : (d:ℤ)+8*D-1 ≤ 16*r ∧ (16*r:ℤ) ≤ d+8*D+14) :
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
    rw [show g x = (gx : S) from rfl,indexGateProduct_shift (g.comp f) hg5 gx r]
    apply indexStart_primitivePair (g.comp f) hg5 res gx gz d r D w hd hD hr hw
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

/-- A product containing the minimal integer-phase slice from `d` to
`9d/8` vanishes over the full primary coefficient ring. -/
theorem indexStart_rootProduct_slice {p e d : ℕ} (h : IndexRootParameters p e d)
    (hd : 100 ≤ d) (w : ℤ) (a : Bool) (k r H D : ℕ) (hle : k+r ≤ H)
    (hD : D=1 ∨ D=2) (hw : w+4*(k:ℤ)=2*d-2*D)
    (hr : (d:ℤ)+8*D-1 ≤ 16*r ∧ (16*r:ℤ) ≤ d+8*D+14) :
    indexGateProduct (indexRootReduce p e d) (indexRootPoint p e d w a) H = indexZeroBlock := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [indexRootProduct_add h,indexRootProduct_add h w a k r,
    indexStart_rootPair_zero h _ a r D hd hD hw hr,indexBlock_zero_mul,indexBlock_mul_zero]

/-- Construct the minimal slice automatically from the two end bounds.
Labels in the coefficient ring are doubled, so an even label is an
integer phase and each step advances it by four. -/
theorem indexStart_rootProduct_zero_of_cover {p e d : ℕ} (h : IndexRootParameters p e d)
    (hd : 100 ≤ d) (w : ℤ) (a : Bool) (H : ℕ) (hEven : w%2=0)
    (hlo : w ≤ 2*(d:ℤ)-2) (hhi : 9*(d:ℤ)-1 ≤ 4*(w+4*(H:ℤ))) :
    indexGateProduct (indexRootReduce p e d) (indexRootPoint p e d w a) H = indexZeroBlock := by
  let k := ((2*(d:ℤ)-w-2)/4).toNat
  let D := ((2*(d:ℤ)-w-4*(k:ℤ))/2).toNat
  let r := (d+8*D+14)/16
  have hk : (k:ℤ)=(2*(d:ℤ)-w-2)/4 := by
    dsimp [k]
    omega
  have hD : D=1 ∨ D=2 := by dsimp [D]; omega
  have hw : w+4*(k:ℤ)=2*d-2*D := by dsimp [D]; omega
  have hr : (d:ℤ)+8*D-1 ≤ 16*r ∧ (16*r:ℤ) ≤ d+8*D+14 := by dsimp [r]; omega
  have hle : k+r≤H := by dsimp [r]; omega
  exact indexStart_rootProduct_slice h hd w a k r H D hle hD hw hr


end FibFrame
