module

public import IndexLateEightMiddle
public import IndexLateEightFinish

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open Polynomial FibonacciMass
open scoped BigOperators
namespace FibFrame.Gates

variable {p e d n : ℕ}

theorem indexLateEight_charge (h : IndexRootParameters p e d) (he : e=(Nat.fib d).factorization p)
    (P : IndexPivotData) (hp : ¬p ∣ P.c.natAbs) (hd : 400 < d) (w : ℤ) (hw : w%4=0)
    (hU : 12*w+24 ≤ 9*(d:ℤ))
    (hGuard : 12*w+24 ≤ 8*(d:ℤ) ∨ 8*(d:ℤ)+24 ≤ 12*w)
    (hCap : (w:ℝ) ≤ (8:ℝ)*d/12+2*(Mode.sixOther.cutoff:ℝ)*n)
    {i : IndexCellNumber n} (hi : indexCells n i=indexPlusNegCell d w) :
    IndexCharged (indexCells n) i p e d (w,true) := by
  classical
  have hRoot : indexEval p e d (w,true) (indexGate (indexCells n i))=0 := by
    rw [hi]
    exact indexLateEight_root h w true (by omega) (by omega)
  refine ⟨hRoot,?_⟩
  intro A Y hA hY
  let m := indexTailSixSplit d w
  have hs : (indexCells n i).1.positive=false := by rw [hi]; rfl
  have hm := (indexLateEight_split_bounds d w hd hU).2.1
  rcases hGuard with hL|hL
  · let k := indexTrim (8*(d:ℤ)-12*w)
    let E := indexEarlierHigh (indexCells n) i k
    let F := ∏ j ∈ indexEarlierLow (indexCells n) i k,indexGate (indexCells n j)
    have hTrim := indexTrim_bounds (8*(d:ℤ)-12*w) (by omega)
    change 48*(k:ℤ) ≤ _ ∧ _ < 48*((k:ℤ)+6) at hTrim
    have hk : k ≤ m := by omega
    have hT : (indexTail false k (m-k)).map (indexEval p e d (w,true))=indexZeroBlock := by
      rw [indexTail_at_reverse h,indexTail_first_pair_zero h hd _ true _ (by omega) (by omega)]
      simp [Block.adj,indexZeroBlock]
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := indexEarlierLow_row (indexCells_inj n) (indexCells_allowed n) i k A hA
    have hR : indexRow A (U false k)=(F*a,F*b) := by rw [← hs]; exact Prod.ext ha hb
    let V := indexRow (a,b) (indexTail false k (m-k))
    have hV : indexRow A (U false m)=(F*V.1,F*V.2) := by
      rw [← Nat.add_sub_of_le hk,indexU_factor,indexRow_mul,hR]
      apply Prod.ext <;> simp only [V,indexRow] <;> ring
    refine indexLateEight_finish h he hd w hU hi hRoot A V F Y E
      (monic_prod_of_monic _ _ (fun j _ => monic (indexCells n j).1 (indexCells n j).2)).ne_zero
      (indexEarlier_split (indexCells n) i k).symm hY hV (indexRow_zero_of_map _ _ _ hT) ?_
    intro j hj
    obtain ⟨hJ,hH⟩ := Finset.mem_filter.mp hj
    have hjs := (Finset.mem_filter.mp hJ).2.2.trans hs
    have hc := indexGateCenter_eq_span (indexCells n j) w
    simp only [hjs,Bool.false_eq_true,ite_false] at hc
    have hS := (indexSpan_height (indexCells n j)).1
    exact indexLateEight_earlier h hd w hw (by omega) hi hJ (by omega)
  · let V := indexRow A (U false m)
    refine indexLateEight_finish h he hd w hU hi hRoot A V 1 Y (indexEarlier (indexCells n) i)
      one_ne_zero (one_mul _) hY (by simp [V,m]) (indexLateEight_middle_row h P hp hd w hw hL hU hCap hs A hA) ?_
    intro j hj
    have hjs := (Finset.mem_filter.mp hj).2.2.trans hs
    have hc := indexGateCenter_eq_span (indexCells n j) w
    simp only [hjs,Bool.false_eq_true,ite_false] at hc
    have hn : 0 ≤ indexSpan (indexCells n j) := by unfold indexSpan; positivity
    exact indexLateEight_earlier h hd w hw (by omega) hi hj (by omega)

end FibFrame.Gates
