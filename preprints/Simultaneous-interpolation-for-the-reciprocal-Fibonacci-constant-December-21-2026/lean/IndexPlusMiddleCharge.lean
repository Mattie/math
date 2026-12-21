module

public import IndexPlusNegCredit

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates

variable {p e d n : ℕ}

/-- The positive segment up to the label and the negative segment beyond
it concatenate to a reverse tail covered by the ordinary fourth pair. -/
theorem indexPlusMiddle_product (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool)
    (hl : 15*(d:ℤ)+24 ≤ 12*w) (hr : 12*w+24 ≤ 16*(d:ℤ)) :
    let A := IndexFamily.fourth.posCell d w
    let B := indexPlusNegCell d w
    let M := indexGateProduct (indexRootReduce p e d) (indexRootPoint p e d w s) (height B.1 B.2)
    (integralPath B.1 B.2).map (indexEval p e d (w,s)) = M.adj ∧
      M.mul ((integralPath A.1 A.2).map (indexEval p e d (w,s))) = indexZeroBlock := by
  dsimp only
  let A := IndexFamily.fourth.posCell d w
  let B := indexPlusNegCell d w
  let H := height A.1 A.2
  let K := height B.1 B.2
  have hA := indexSpan_height A
  rw [show A = IndexFamily.fourth.posCell d w from rfl,
    indexSpan_posCell .fourth d w (by change 15*(d:ℤ) < 12*w; omega)] at hA
  change 48*((H:ℤ)-2) ≤ 12*w-15*d ∧ 12*w-15*d < 48*((H:ℤ)-1) at hA
  let w₀ := w-4*(H:ℤ)
  have hW : 15*(d:ℤ)-96 ≤ 12*w₀ ∧ 12*w₀+24 ≤ 15*d := by dsimp [w₀]; omega
  have hR : 12*w₀ < 18*(d:ℤ) := by omega
  have hB := indexSpan_height B
  rw [show B = indexPlusNegCell d w from rfl,indexPlusNegCell_span d w (by omega)] at hB
  change 48*((K:ℤ)-2) ≤ 18*d-12*w ∧ 18*d-12*w < 48*((K:ℤ)-1) at hB
  have h₁ : 16*(d:ℤ)+24 ≤ 12*(w₀+4*((H+K:ℕ):ℤ)) := by
    dsimp [w₀]
    omega
  -- The fourth crossing itself has no parity restriction.
  let J := (5*(d:ℤ)-4*w₀-2)/16
  have hK₀ : 0 ≤ J := by dsimp [J] at *; omega
  let l := J.toNat
  have hl₀ : (l:ℤ)=J := Int.toNat_of_nonneg hK₀
  let W := w₀+4*(l:ℤ)
  have hj : 2 ≤ 5*(d:ℤ)-4*W ∧ 5*(d:ℤ)-4*W ≤ 17 := by dsimp [W,J] at *; omega
  have hi : 1 ≤ 4*(d:ℤ)-3*W := by omega
  let i := (4*(d:ℤ)-3*W).toNat
  let j := (5*(d:ℤ)-4*W).toNat
  have hia : (i:ℤ)=4*d-3*W := Int.toNat_of_nonneg (by omega)
  have hja : (j:ℤ)=5*d-4*W := Int.toNat_of_nonneg (by omega)
  let r := (i+11)/12
  have hlen : l+r ≤ H+K := by
    change 16*(d:ℤ)+24 ≤ 12*(w₀+4*((H+K:ℕ):ℤ)) at h₁
    dsimp [W,r] at *
    omega
  have hPair : IndexPairWitness d W r :=
    .fourth i j ⟨by omega,by dsimp [r]; omega,by dsimp [r]; omega⟩
      ⟨by omega,by omega,by dsimp [r]; omega⟩ hia hja
  have hProd := indexRootProduct_slice h (by omega) w₀ s l r (H+K) hlen hPair
  refine ⟨?_,?_⟩
  · change (U false K).map (indexEval p e d (w,s)) = _
    exact indexReverse_at h (w,s) K
  · change
      (indexGateProduct (indexRootReduce p e d) (indexRootPoint p e d w s) K).mul
        ((U true H).map (indexEval p e d (w,s))) = indexZeroBlock
    rw [indexForward_at h (w,s) H]
    have h := indexRootProduct_add h w₀ s H K
    rw [show w₀+4*(H:ℤ)=w by dsimp [w₀]; ring] at h
    exact h.symm.trans hProd

theorem indexPlusMiddle_earlier_unit (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hw : indexPlusNegPhase w s)
    (hl : 15*(d:ℤ)+24 ≤ 12*w) (hr : 12*w < 18*(d:ℤ))
    {i j : IndexCellNumber n} (hi : indexCells n i = indexPlusNegCell d w)
    (hj : j ∈ indexEarlier (indexCells n) i) :
    IsUnit (indexEval p e d (w,s) (indexGate (indexCells n j))) := by
  have hjs := (Finset.mem_filter.mp hj).2.1
  have hsign := (Finset.mem_filter.mp hj).2.2
  rw [hi] at hsign
  change (indexCells n j).1.positive = false at hsign
  have hv := indexSpan_earlier n hj
  rw [hi,indexPlusNegCell_span d w hr] at hv
  have hC := indexGateCenter_eq_span (indexCells n j) w
  simp only [hsign,Bool.false_eq_true,ite_false] at hC
  have hSpan : 0 ≤ indexSpan (indexCells n j) := by
    unfold indexSpan
    positivity
  rcases indexPlusNeg_band h hd w s hw _ _ (indexCells_allowed n j) hsign
      (by omega) (by omega) with hU|he
  · exact hU
  · exact (hjs.ne (indexCells_inj n (he.trans hi.symm))).elim

theorem indexPlusMiddle_charge (h : IndexRootParameters p e d) (P : IndexPivotData)
    (hp : ¬p ∣ P.c.natAbs) (hd : 400 < d) (w : ℤ) (s : Bool) (hw : indexPlusNegPhase w s)
    (hl : 15*(d:ℤ)+24 ≤ 12*w) (hr : 12*w+24 ≤ 16*(d:ℤ))
    (i j : IndexCellNumber n) (hi : indexCells n i = indexPlusNegCell d w)
    (hj : indexCells n j = IndexFamily.fourth.posCell d w) :
    IndexCharged (indexCells n) i p e d (w,s) := by
  have hPos : (indexCells n j).1.positive = true := by rw [hj]; rfl
  have hNeg : (indexCells n i).1.positive = false := by rw [hi]; rfl
  have hji := indexCells_positive_first n hPos hNeg
  have hRoot : indexEval p e d (w,s) (indexGate (indexCells n i)) = 0 := by
    rw [hi]
    exact indexCharge_eightNeg h w s _ (indexPlusNegCell_allowed d w (by omega)).1
      (Or.inr (Int.toNat_of_nonneg (indexPlusNegRem_pos d w (by omega)).le))
  have hEarlier : indexEval p e d (w,s) (indexGate (indexCells n j)) = 0 := by
    rw [hj]
    have hl' : IndexFamily.fourth.left*d < 12*w := by change 15*(d:ℤ) < 12*w; omega
    exact indexCharge_eightPos h w s _ (IndexFamily.fourth.posCell_allowed d w hl').1
      (Or.inl (Int.toNat_of_nonneg (IndexFamily.fourth.posRem_pos d w hl').le))
  let M := indexGateProduct (indexRootReduce p e d) (indexRootPoint p e d w s)
    (height (indexPlusNegCell d w).1 (indexPlusNegCell d w).2)
  have hh := indexPlusMiddle_product h hd w s hl hr
  refine indexGate_charge_middle (indexCells_allowed n) i j hji (w,s) hRoot hEarlier ?_ M ?_ ?_ ?_
  · intro l hL
    exact indexPlusMiddle_earlier_unit h hd w s hw hl (by omega) hi hL
  · rw [hi]
    exact hh.1
  · rw [hj]
    exact hh.2
  · intro S _ _ g
    rw [hj]
    exact indexMiddle_pivot h P hp hd .fourth w s hl hr S g

def indexPlusMiddleWindowHi (n d : ℕ) : ℝ :=
  min ((16:ℝ)*d/12) ((15:ℝ)*d/12+2*(Mode.eightPos.cutoff:ℝ)*n)-2

def indexPlusMiddleGuard (d : ℕ) (w : ℤ) : Prop :=
  12*w+24 ≤ 15*(d:ℤ) ∨ 15*(d:ℤ)+24 ≤ 12*w

instance (d : ℕ) (w : ℤ) : Decidable (indexPlusMiddleGuard d w) := by
  unfold indexPlusMiddleGuard
  infer_instance

theorem indexPlusMiddleWindow_room (n d : ℕ) (w : ℤ)
    (hhi : (w:ℝ) ≤ indexPlusMiddleWindowHi n d) : 12*w+24 ≤ 16*(d:ℤ) := by
  have hh := min_le_left ((16:ℝ)*d/12) ((15:ℝ)*d/12+2*(Mode.eightPos.cutoff:ℝ)*n)
  have h : 12*(w:ℝ)+24 ≤ 16*(d:ℝ) := by
    unfold indexPlusMiddleWindowHi at hhi
    linarith only [hhi,hh]
  exact_mod_cast h

theorem indexPlusMiddle_window_charge (h : IndexRootParameters p e d) (P : IndexPivotData)
    (hp : ¬p ∣ P.c.natAbs) (hd : 400 < d) (w : ℤ) (s : Bool) (hw : indexPlusNegPhase w s)
    (hg : indexPlusMiddleGuard d w) (hhi : (w:ℝ) ≤ indexPlusMiddleWindowHi n d)
    (i : IndexCellNumber n) (hi : indexCells n i = indexPlusNegCell d w) :
    IndexCharged (indexCells n) i p e d (w,s) := by
  have hRoom := indexPlusMiddleWindow_room n d w hhi
  rcases hg with hg|hg
  · have hLo : (w:ℝ) ≤ indexPlusNegWindowHi d := by
      have hh : 12*(w:ℝ)+24 ≤ 15*(d:ℝ) := by exact_mod_cast hg
      unfold indexPlusNegWindowHi
      linarith only [hh]
    exact indexPlusNeg_charge h hd w s hw hLo i hi
  · have hh := min_le_right ((16:ℝ)*d/12) ((15:ℝ)*d/12+2*(Mode.eightPos.cutoff:ℝ)*n)
    have hCap : (w:ℝ) ≤ IndexFamily.fourth.windowHi n d := by
      change (w:ℝ) ≤ (15:ℝ)*d/12+2*(Mode.eightPos.cutoff:ℝ)*n
      unfold indexPlusMiddleWindowHi at hhi
      linarith only [hhi,hh]
    have hjm := indexPos_mem_cells .fourth n d w (by change 15*(d:ℤ) < 12*w; omega) hCap
    let j := (indexOrder n).symm ⟨_,hjm⟩
    have hj : indexCells n j = IndexFamily.fourth.posCell d w :=
      congrArg Subtype.val ((indexOrder n).apply_symm_apply _)
    exact indexPlusMiddle_charge h P hp hd w s hw hg hRoom i j hi hj

end FibFrame.Gates
