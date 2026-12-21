module

public import IndexOriginBand

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass FibonacciSpacing
namespace FibFrame.Gates
variable {p e d n : ℕ}

/-- The split precedes the final pair and follows the block starting with
the double step. All labels in this file are doubled. -/
def indexOriginSplit (d : ℕ) (w : ℤ) := indexTrim (4*(d:ℤ)-12*w)

theorem indexOriginSplit_room (hd : 400 < d) (w : ℤ) (hr : 12*w+24 ≤ 3*(d:ℤ)) :
    3*(d:ℤ) < 12*(w+4*(indexOriginSplit d w:ℤ)) ∧
    12*(w+4*(indexOriginSplit d w:ℤ))+24 ≤ 4*(d:ℤ) := by
  have h := indexTrim_bounds (4*(d:ℤ)-12*w) (by omega)
  unfold indexOriginSplit
  omega

theorem indexOrigin_final (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hw : w%2=0) (hr : 12*w+24 ≤ 3*(d:ℤ))
    {i : IndexCellNumber n} (hi : indexCells n i = IndexFamily.firstEven.negCell d w) :
    let k := indexOriginSplit d w
    let H := height (indexCells n i).1 (indexCells n i).2
    k ≤ H ∧ (indexTail false k (H-k)).map (indexEval p e d (w,s)) = indexZeroBlock := by
  rw [hi]
  exact indexNeg_short_tail h (by omega) .firstEven w s hw
    (by change 12*w+24 ≤ 4*(d:ℤ); omega) (by change 12*w < 6*(d:ℤ); omega)

def originPosCell (w : ℤ) : Cell := (.onePos,(w/2).toNat)

theorem indexOrigin_positive_mem (n : ℕ) (w : ℤ) (hl : 2 ≤ w) (hw : w%2=0)
    (hcap : (w:ℝ) ≤ 2*(Mode.onePos.cutoff:ℝ)*n) : originPosCell w ∈ cells n := by
  refine mem_cells_real.mpr ⟨⟨by change 0 < (w/2).toNat; omega,trivial⟩,?_⟩
  have hh : 2*((w/2).toNat:ℝ) = w := by exact_mod_cast (show 2*((w/2).toNat:ℤ) = w by omega)
  change ((w/2).toNat:ℝ) ≤ ((1:ℕ):ℝ)*(Mode.onePos.cutoff:ℝ)*n
  rw [Nat.cast_one]
  linarith only [hh,hcap]

theorem indexOrigin_middle_zero (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hw : w%2=0) (hl : 2 ≤ w) (hr : 12*w+24 ≤ 3*(d:ℤ)) :
    let M := indexGateProduct (indexRootReduce p e d) (indexRootPoint p e d w s) (indexOriginSplit d w)
    M.mul ((integralPath .onePos (w/2).toNat).map (indexEval p e d (w,s))) = indexZeroBlock := by
  dsimp only
  let H := height .onePos (w/2).toNat
  have hh : H = (w/2).toNat/2+2 := rfl
  have he := indexRootProduct_add h (w-4*(H:ℤ)) s H (indexOriginSplit d w)
  rw [show w-4*(H:ℤ)+4*(H:ℤ)=w by ring] at he
  rw [integralPath,show Mode.onePos.positive=true from rfl,indexForward_at h,← he]
  have hb := (indexOriginSplit_room hd w hr).1
  apply indexOrigin_zero h hd <;> omega

theorem indexOrigin_positive (h : IndexRootParameters p e d) (P : IndexPivotData)
    (hp : ¬p ∣ P.c.natAbs) (hd : 400 < d) (w : ℤ) (s : Bool) (hw : w%2=0)
    (hl : 2 ≤ w) (hr : 12*w+24 ≤ 3*(d:ℤ))
    (hcap : (w:ℝ) ≤ 2*(Mode.onePos.cutoff:ℝ)*n)
    {i : IndexCellNumber n} (hi : indexCells n i = IndexFamily.firstEven.negCell d w) :
    IndexTwice (indexCells n) i p e d (w,s) := by
  have hm := indexOrigin_positive_mem n w hl hw hcap
  let j := (indexOrder n).symm ⟨_,hm⟩
  have hj : indexCells n j = originPosCell w := congrArg Subtype.val ((indexOrder n).apply_symm_apply _)
  have hs : (indexCells n i).1.positive = false := by rw [hi]; rfl
  have hji := indexCells_positive_first n (i:=j) (by rw [hj]; rfl) hs
  let H := height (indexCells n i).1 (indexCells n i).2
  let k := indexOriginSplit d w
  obtain ⟨hk,hLast⟩ := indexOrigin_final h hd w s hw hr hi
  let M := indexGateProduct (indexRootReduce p e d) (indexRootPoint p e d w s) k
  refine indexTwice_middle (indexCells_allowed n) i j hji (w,s) k (H-k)
    (Nat.add_sub_of_le hk) ?_ ?_ ?_ M ?_ ?_ ?_
  · rw [hs]
    exact hLast
  · rw [hj]
    exact indexOrigin_one h w s (w/2).toNat (by omega) true (by simp only [ite_true]; omega)
  · intro l hh
    have hspan : 0 ≤ indexSpan (indexCells n l) := by unfold indexSpan; positivity
    rcases indexOrigin_earlier h hd w s hw hr hi hh (by omega) with hu|he
    · exact hu
    · have ht := (indexCells_allowed n l).1
      rw [he] at ht
      change 0 < (-w/2).toNat at ht
      omega
  · rw [hs]
    exact indexReverse_at h _ k
  · rw [hj]
    exact indexOrigin_middle_zero h hd w s hw hl hr
  · intro S _ _ g
    rw [hj]
    exact indexOrigin_positive_pivot h P hp hd w s hw hl hr S g

end FibFrame.Gates
