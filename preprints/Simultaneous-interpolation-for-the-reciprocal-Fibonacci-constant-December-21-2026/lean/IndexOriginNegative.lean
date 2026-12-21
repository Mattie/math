module

public import IndexOriginPositive
public import IndexLiftSquare

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass FibonacciSpacing
namespace FibFrame.Gates
variable {p e d n : ℕ}

theorem indexOrigin_negative (h : IndexRootParameters p e d) (P : IndexPivotData)
    (hp : ¬p ∣ P.c.natAbs) (hd : 400 < d) (w : ℤ) (s : Bool) (hw : w%2=0)
    (hl : w ≤ -2) (hr : 12*w+24 ≤ 3*(d:ℤ))
    {i : IndexCellNumber n} (hi : indexCells n i = IndexFamily.firstEven.negCell d w) :
    IndexTwice (indexCells n) i p e d (w,s) := by
  classical
  let H := height (indexCells n i).1 (indexCells n i).2
  let k := indexTrim (-12*w)
  let J := height .oneNeg (-w/2).toNat
  let m := indexOriginSplit d w
  have hs : (indexCells n i).1.positive = false := by rw [hi]; rfl
  have hcut := indexTrim_bounds (-12*w) (by omega)
  change 48*(k:ℤ) ≤ -12*w-24 ∧ -12*w < 48*((k:ℤ)+6) at hcut
  have hsplit : 3*(d:ℤ) < 12*(w+4*(m:ℤ)) := (indexOriginSplit_room hd w hr).1
  have hk : k ≤ m := by omega
  obtain ⟨hm,hLast⟩ := indexOrigin_final h hd w s hw hr hi
  change m ≤ H at hm
  have hFirst : (indexTail false k (m-k)).map (indexEval p e d (w,s)) = indexZeroBlock := by
    rw [indexTail_at_reverse h]
    have hz := indexOrigin_zero h hd (w+4*(k:ℤ)) s (m-k) (by omega) (by omega) (by omega)
    rw [hz]
    simp [Block.adj,indexZeroBlock]
  have hclass (j) (hj : j ∈ indexEarlierHigh (indexCells n) i k) :
      IsUnit (indexEval p e d (w,s) (indexGate (indexCells n j))) ∨
        indexCells n j = originOneCell w := by
    obtain ⟨hj₁,hj₂⟩ := Finset.mem_filter.mp hj
    have hspan := (indexSpan_height (indexCells n j)).1
    exact indexOrigin_earlier h hd w s hw hr hi hj₁ (by omega)
  by_cases hJ : ∃ j ∈ indexEarlierHigh (indexCells n) i k, indexCells n j = originOneCell w
  · obtain ⟨j,hj,hj'⟩ := hJ
    obtain ⟨hK,hdet,hPivot⟩ := indexOrigin_negative_pivot h P hp hd w s hw hl
    change k < J at hK
    have hJ : J = (-w/2).toNat/2+2 := rfl
    have hjm : J ≤ m := by omega
    have he : k + (J-k + (m-J)) = m := by omega
    refine indexTwice_exception (indexCells_inj n) (indexCells_allowed n) i j (w,s)
      k (J-k) (m-J) (H-m) hj ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [he,Nat.add_sub_of_le hm]
    · rw [hj',Nat.add_sub_of_le hK.le]
      rfl
    · rw [he,hs]
      exact hLast
    · rw [hj']
      exact indexOrigin_one h w s (-w/2).toNat (by omega) false (by simp only [Bool.false_eq_true,ite_false]; omega)
    · rw [hs,show J-k+(m-J)=m-k by omega]
      exact hFirst
    · rw [hs,hj']
      exact hdet
    · intro l hL
      obtain ⟨hlj,hL⟩ := Finset.mem_erase.mp hL
      exact (hclass l hL).resolve_right (fun he' => hlj (indexCells_inj n (he'.trans hj'.symm)))
    · rw [hs]
      exact hPivot
  · refine indexTwice_short (indexCells_inj n) (indexCells_allowed n) i (w,s)
      k (m-k) (H-m) ?_ ?_ ?_ ?_
    · rw [Nat.add_sub_of_le hk,Nat.add_sub_of_le hm]
    · exact fun j hj => (hclass j hj).resolve_right (fun hj' => hJ ⟨j,hj,hj'⟩)
    · rw [hs]
      exact hFirst
    · rw [Nat.add_sub_of_le hk,hs]
      exact hLast

theorem indexOrigin_twice (h : IndexRootParameters p e d) (P : IndexPivotData)
    (hp : ¬p ∣ P.c.natAbs) (hd : 400 < d) (w : ℤ) (s : Bool) (hw : w%2=0)
    (hl : 2 ≤ |w|) (hr : 12*w+24 ≤ 3*(d:ℤ))
    (hcap : (w:ℝ) ≤ 2*(Mode.onePos.cutoff:ℝ)*n)
    {i : IndexCellNumber n} (hi : indexCells n i = IndexFamily.firstEven.negCell d w) :
    IndexDoubleCharged (indexCells n) i p e d (w,s) := by
  have htw : IndexTwice (indexCells n) i p e d (w,s) := by
    rcases le_abs.mp hl with h₁|h₂
    · exact indexOrigin_positive h P hp hd w s hw h₁ hr hcap hi
    · exact indexOrigin_negative h P hp hd w s hw (by omega) hr hi
  apply IndexDoubleCharged.of_square
  intro A Y hA hY
  obtain ⟨Q,hQ,hYY⟩ := htw A Y hA hY
  exact indexLift_cancel_eval h _ hQ hYY

end FibFrame.Gates
