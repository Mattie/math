module

public import IndexLateEightGeometry

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates

variable {p e d n : ℕ}

theorem indexLateEight_middle_row (h : IndexRootParameters p e d) (P : IndexPivotData)
    (hp : ¬p ∣ P.c.natAbs) (hd : 400 < d) (w : ℤ) (hw : w%4=0)
    (hL : 8*(d:ℤ)+24 ≤ 12*w) (hU : 12*w+24 ≤ 9*(d:ℤ))
    (hCap : (w:ℝ) ≤ (8:ℝ)*d/12+2*(Mode.sixOther.cutoff:ℝ)*n)
    {i : IndexCellNumber n} (hi : (indexCells n i).1.positive=false)
    (A : Packed.O[X] × Packed.O[X]) (hA : ∀ j : IndexCellNumber n, j < i → indexOutput (indexCells n) A j=0) :
    Prod.map (indexEval p e d (w,true)) (indexEval p e d (w,true))
      (indexRow A (U false (indexTailSixSplit d w))) = (0,0) := by
  let j := (indexOrder n).symm ⟨_,indexTailPos_mem n d w (by omega) (by omega) hCap⟩
  have hj : indexCells n j=indexTailPosCell d w :=
    congrArg Subtype.val ((indexOrder n).apply_symm_apply _)
  have hji := indexCells_positive_first n (show (indexCells n j).1.positive=true by rw [hj]; rfl) hi
  let f := indexEval p e d (w,true)
  let X := indexTailPosCell d w
  let K := height X.1 X.2
  let m := indexTailSixSplit d w
  let M := indexGateProduct (indexRootReduce p e d) (indexRootPoint p e d w true) m
  have hG : f (indexGate (indexCells n j))=0 := by
    rw [hj]
    exact indexTail_sixOther_root h w true _ (indexTailPos_remainder d w (by omega))
      (indexTailPos_allowed d w (by omega) (by omega)).1 (by omega) (fun _ => rfl)
  have hM : (U false m).map f=M.adj := indexReverse_at h (w,true) m
  have hCross : M.mul ((integralPath (indexCells n j).1 (indexCells n j).2).map f)=indexZeroBlock := by
    rw [hj]
    have hA := indexSpan_height X
    rw [show X = indexTailPosCell d w from rfl,indexTailPos_span d w (by omega)] at hA
    change 48*((K:ℤ)-2) ≤ _ ∧ _ < 48*((K:ℤ)-1) at hA
    change M.mul ((U true K).map f)=indexZeroBlock
    rw [indexForward_at h]
    have he := indexRootProduct_add h (w-4*(K:ℤ)) true K m
    rw [show w-4*(K:ℤ)+4*(K:ℤ)=w by ring] at he
    rw [← he]
    have hm := (indexLateEight_split_bounds d w hd hU).2.1
    apply indexTail_first_pair_zero h hd _ true (K+m) (by omega)
    push_cast
    linarith only [hm]
  obtain ⟨h₁,h₂⟩ := indexRow_vanish_of_output (indexCells_allowed n j) (AdjoinRoot.mk_eq_zero.mp (hA j hji))
  have hRow : indexRow (Prod.map f f A) ((integralPath (indexCells n j).1 (indexCells n j).2).map f) = (0,0) := by
    rw [← indexRow_map]
    apply Prod.ext
    · change f (indexRow A _).1=0
      simpa [show f (poly (indexCells n j).1 (indexCells n j).2)=0 from hG] using map_dvd f h₁
    · change f (indexRow A _).2=0
      simpa [show f (poly (indexCells n j).1 (indexCells n j).2)=0 from hG] using map_dvd f h₂
  suffices hz : ∀ (S : Type) [CommRing S] [IsLocalRing S] (g : IndexRootRing p e d →+* S),
      indexRow (Prod.map (g.comp f) (g.comp f) A) ((U false m).map (g.comp f)) = (0,0) by
    have hx (S : Type) [CommRing S] [IsLocalRing S] (g : IndexRootRing p e d →+* S) :=
      (indexRow_map (g.comp f) A (U false m)).trans (hz S g)
    exact Prod.ext (indexEqZero_of_locals _ (fun S _ _ g => congrArg Prod.fst (hx S g)))
      (indexEqZero_of_locals _ (fun S _ _ g => congrArg Prod.snd (hx S g)))
  intro S _ _ g
  let F := g.comp f
  have hRev : (U false m).map F=(M.map g).adj := by
    rw [← Block.map_map,hM,Block.map_adj]
  have hZero : (M.map g).mul ((integralPath (indexCells n j).1 (indexCells n j).2).map F)=indexZeroBlock := by
    rw [← Block.map_map,← Block.map_mul,hCross]
    simp [indexZeroBlock,Block.map]
  have hZRow : indexRow (Prod.map F F A) ((integralPath (indexCells n j).1 (indexCells n j).2).map F)=(0,0) := by
    rw [← Block.map_map]
    change indexRow (Prod.map g g (Prod.map f f A)) (((integralPath (indexCells n j).1 (indexCells n j).2).map f).map g) = _
    rw [← indexRow_map,hRow]
    simp
  have hPivot := indexHalf_middle_pivot false h P hp hd w true
    (by simpa [indexHalfLeft] using hL) (by simpa [indexHalfRight] using hU) S g
  change ∃ a b : Fin 2, IsUnit (((integralPath (indexHalfPosCell false d w).1
    (indexHalfPosCell false d w).2).map F).mat a b) at hPivot
  rw [← indexTailPos_path,← hj] at hPivot
  obtain ⟨a,b,hu⟩ := hPivot
  change indexRow (Prod.map F F A) ((U false m).map F)=(0,0)
  rw [hRev]
  exact indexMiddle_charge _ _ _ a b hu hZero hZRow

end FibFrame.Gates
