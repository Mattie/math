module

public import IndexRawGeometry

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates
open Packed

variable {p e d : ℕ}

theorem indexPos_raw_slot (f : IndexFamily) (d : ℕ) (w : ℤ)
    (hl : f.left*d < 12*w) :
    let B := f.posCell d w
    let H := height B.1 B.2
    ∃ v < H, ∃ b, indexRawOffset B.1.slope b ∧
      indexRawCenter B.1.slope (w-4*(H:ℤ)+4*(v:ℤ)) b = f.left*d := by
  dsimp only
  let B := f.posCell d w
  let H := height B.1 B.2
  let J := turn B.1 B.2
  let b := index B.1 B.2
  have hs : B.1.positive = true := f.posCell_sign d w
  have hr : allowed B.1 B.2 := f.posCell_allowed d w hl
  obtain ⟨hJ,hH,he⟩ := turn_pos hr (by rw [hs])
  change 0 < J at hJ
  change J ≤ H at hH
  have hd := index_bounds hr
  have hb : indexRawOffset B.1.slope b := by
    change indexRawOffset f.posMode.slope (index f.posMode (f.posRem d w).toNat)
    simp only [B,IndexFamily.posCell] at hd
    cases f <;> norm_num [IndexFamily.posMode,Mode.slope,start,indexRawOffset] at hd ⊢ <;> omega
  have hv : H-J < H := Nat.sub_lt (hJ.trans_le hH) hJ
  refine ⟨H-J,hv,b,hb,?_⟩
  have hSpan := indexSpan_posCell f d w hl
  change indexSpan B = _ at hSpan
  have hslot : (B.2:ℤ)+(b:ℤ) = 2*(B.1.slope:ℤ)*J := by exact_mod_cast he
  have hSpan' : ((24/B.1.slope:ℕ):ℤ)*(B.1.slope:ℤ) = 24 := by
    change ((24/f.posMode.slope:ℕ):ℤ)*(f.posMode.slope:ℤ) = 24
    cases f <;> decide
  have he' : (H:ℤ)-(J:ℤ) = ((H-J:ℕ):ℤ) := by rw [Nat.cast_sub hH]
  unfold indexRawCenter
  have he₀ : f.left*d = 12*w-indexSpan B := by omega
  rw [← he',he₀]
  change 12*(w-4*(H:ℤ)+4*((H:ℤ)-J))+((24/B.1.slope:ℕ):ℤ)*b =
      12*w-((24/B.1.slope:ℕ):ℤ)*B.2
  linear_combination (norm := ring_nf)
    ((24/B.1.slope:ℕ):ℤ)*hslot + 2*(J:ℤ)*hSpan'

theorem indexMiddle_product {p e d : ℕ} (h : IndexRootParameters p e d)
    (hd : 200 ≤ d) (f : IndexFamily) (w : ℤ) (s : Bool) (hw : f.parity w)
    (hl : f.left*d+24 ≤ 12*w) (hr : 12*w+24 ≤ f.right*d) :
    let A := f.posCell d w
    let B := f.negCell d w
    let M := indexGateProduct (indexRootReduce p e d) (indexRootPoint p e d w s) (height B.1 B.2)
    (integralPath B.1 B.2).map (indexEval p e d (w,s)) = M.adj ∧
      M.mul ((integralPath A.1 A.2).map (indexEval p e d (w,s))) = indexZeroBlock := by
  dsimp only
  let A := f.posCell d w
  let B := f.negCell d w
  let H := height A.1 A.2
  let K := height B.1 B.2
  have hA := indexSpan_height A
  have hB := indexSpan_height B
  rw [show A = f.posCell d w from rfl,indexSpan_posCell f d w (by omega)] at hA
  rw [show B = f.negCell d w from rfl,indexSpan_negCell f d w (by omega) hw] at hB
  change 48*((H:ℤ)-2) ≤ 12*w-f.left*d ∧ 12*w-f.left*d < 48*((H:ℤ)-1) at hA
  change 48*((K:ℤ)-2) ≤ f.right*d-12*w ∧ f.right*d-12*w < 48*((K:ℤ)-1) at hB
  refine ⟨?_,?_⟩
  · rw [integralPath,f.negCell_sign]
    exact indexReverse_at h (w,s) K
  · rw [integralPath,f.posCell_sign,indexForward_at h]
    have hh := indexRootProduct_add h (w-4*(H:ℤ)) s H K
    rw [show w-4*(H:ℤ)+4*(H:ℤ)=w by ring] at hh
    change (indexGateProduct (indexRootReduce p e d) (indexRootPoint p e d w s) K).mul
      (indexGateProduct (indexRootReduce p e d) (indexRootPoint p e d (w-4*(H:ℤ)) s) H) =
        indexZeroBlock
    rw [← hh]
    obtain ⟨j,r,hjr,hR⟩ := f.contains_pair d (H+K) (w-4*(H:ℤ)) hd (by omega)
      (by push_cast; omega) ((f.parity_shift w (-(H:ℤ))).mpr hw)
    exact indexRootProduct_slice h (by omega) _ s j r (H+K) hjr hR

theorem indexMiddle_pivot {p e d : ℕ} (h : IndexRootParameters p e d) (P : IndexPivotData)
    (hp : ¬ p ∣ P.c.natAbs) (hd : 400 < d) (f : IndexFamily) (w : ℤ) (s : Bool)
    (hl : f.left*d+24 ≤ 12*w) (hr : 12*w+24 ≤ f.right*d)
    (R : Type) [CommRing R] [IsLocalRing R] (g : IndexRootRing p e d →+* R) :
    let A := f.posCell d w
    ∃ i j : Fin 2, IsUnit (((integralPath A.1 A.2).map (g.comp (indexEval p e d (w,s)))).mat i j) := by
  dsimp only
  let A := f.posCell d w
  let H := height A.1 A.2
  have hA := indexSpan_height A
  rw [show A = f.posCell d w from rfl,indexSpan_posCell f d w (by omega)] at hA
  change 48*((H:ℤ)-2) ≤ 12*w-f.left*d ∧ 12*w-f.left*d < 48*((H:ℤ)-1) at hA
  obtain ⟨v,hv,b,hb,hRef⟩ := indexPos_raw_slot f d w (by omega)
  rw [← Block.map_map,integralPath,f.posCell_sign,indexForward_at h]
  exact indexBlock_unit_of_top _ (indexRootProduct_top h P hp (w-4*(H:ℤ)) s H v hv
    (indexRawPath_left f d H v hd _ b (by omega) (by omega) hb hRef)) g

end FibFrame.Gates
