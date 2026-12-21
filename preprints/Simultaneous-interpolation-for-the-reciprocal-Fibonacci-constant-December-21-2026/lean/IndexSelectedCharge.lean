module

public import IndexException

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates

variable {p e d n : ℕ}
abbrev IndexCellNumber (n : ℕ) := Fin (Fintype.card (cells n : Type))

private theorem earlier_index {i j : IndexCellNumber n}
    (hj : j ∈ indexEarlier (indexCells n) i) : j < i :=
  (Finset.mem_filter.mp hj).2.1

private theorem earlier_sign {i j : IndexCellNumber n}
    (hj : j ∈ indexEarlier (indexCells n) i) :
    (indexCells n j).1.positive = (indexCells n i).1.positive :=
  (Finset.mem_filter.mp hj).2.2

private theorem earlier_index_same_cell {i j : IndexCellNumber n}
    (hj : j ∈ indexEarlier (indexCells n) i) (he : indexCells n j = indexCells n i) : False :=
  (earlier_index hj).ne (indexCells_inj n he)

private theorem earlier_high_pos_class (f : IndexFamily) (h : IndexRootParameters p e d)
    (hd : 400 < d) (w : ℤ) (s : Bool) (hw : f.parity w) (hs : f.signOK s)
    (hl : f.left*d < 12*w) (hr : f.right*d+24 ≤ 12*w)
    {i j : IndexCellNumber n} (hi : indexCells n i = f.posCell d w)
    (hj : j ∈ indexEarlierHigh (indexCells n) i (indexTrim (12*w-f.right*d))) :
    IsUnit (indexEval p e d (w,s) (indexGate (indexCells n j))) ∨
      f = .fifth ∧ indexCells n j = indexExceptionCell d w := by
  have hj₀ := (Finset.mem_filter.mp hj).1
  have hjH := (Finset.mem_filter.mp hj).2
  have hsign := earlier_sign hj₀
  rw [hi,f.posCell_sign] at hsign
  have hv := indexSpan_earlier n hj₀
  rw [hi,indexSpan_posCell f d w hl] at hv
  have hC := indexGateCenter_eq_span (indexCells n j) w
  simp only [hsign,ite_true] at hC
  have hT := (indexTrim_bounds (12*w-f.right*d) (by omega)).2
  have hHeight := (indexSpan_height (indexCells n j)).1
  rcases indexEarlier_classification f h hd w s hw hs _ _ (indexCells_allowed n j)
      (by omega) (by omega) with hU|hEq|hE
  · exact Or.inl hU
  · rw [hsign] at hEq
    exact (earlier_index_same_cell hj₀ (hEq.trans hi.symm)).elim
  · exact Or.inr hE

private theorem earlier_high_neg_unit (f : IndexFamily) (h : IndexRootParameters p e d)
    (hd : 400 < d) (w : ℤ) (s : Bool) (hw : f.parity w) (hs : f.signOK s)
    (hr : 12*w < f.right*d)
    {i j : IndexCellNumber n} (hi : indexCells n i = f.negCell d w)
    (hk : ℕ) (hLo : f.left*d - 400 ≤ 12*w + 48*((hk:ℤ)-1))
    (hj : j ∈ indexEarlier (indexCells n) i) (hjH : hk < height (indexCells n j).1 (indexCells n j).2) :
    IsUnit (indexEval p e d (w,s) (indexGate (indexCells n j))) := by
  have hsign := earlier_sign hj
  rw [hi,f.negCell_sign] at hsign
  have hv := indexSpan_earlier n hj
  rw [hi,indexSpan_negCell f d w hr hw] at hv
  have hC := indexGateCenter_eq_span (indexCells n j) w
  simp only [hsign,Bool.false_eq_true,ite_false] at hC
  have hHeight := (indexSpan_height (indexCells n j)).1
  rcases indexEarlier_classification f h hd w s hw hs _ _ (indexCells_allowed n j)
      (by omega) (by omega) with hU|hEq|⟨_,hE⟩
  · exact hU
  · rw [hsign] at hEq
    exact (earlier_index_same_cell hj (hEq.trans hi.symm)).elim
  · have he : indexCells n j = indexExceptionCell d w := hE
    rw [he] at hsign
    exact Bool.noConfusion hsign

theorem indexSelected_positive {i : IndexCellNumber n} (f : IndexFamily)
    (h : IndexRootParameters p e d) (P : IndexPivotData) (hp : ¬p ∣ P.c.natAbs)
    (hd : 400 < d) (w : ℤ) (s : Bool) (hw : f.parity w) (hs : f.signOK s)
    (hl : f.left*d < 12*w) (hr : f.right*d+24 ≤ 12*w)
    (hi : indexCells n i = f.posCell d w) :
    IndexCharged (indexCells n) i p e d (w,s) := by
  classical
  let k := indexTrim (12*w-f.right*d)
  let H := height (indexCells n i).1 (indexCells n i).2
  have hRoot : indexEval p e d (w,s) (indexGate (indexCells n i)) = 0 :=
    hi.symm ▸ indexSelected_pos_root f h w s hw hl
  have hsign : (indexCells n i).1.positive = true := hi.symm ▸ f.posCell_sign d w
  obtain ⟨hk,hTail⟩ := indexPos_short_tail h (by omega) f w s hw hl hr
  have hK : k ≤ H := by change k ≤ height (indexCells n i).1 (indexCells n i).2; rw [hi]; exact hk
  have hT : (indexTail (indexCells n i).1.positive k (H-k)).map (indexEval p e d (w,s)) =
      indexZeroBlock := by
    rw [hsign]
    change (indexTail true k (height (indexCells n i).1 (indexCells n i).2-k)).map _ = _
    rw [hi]
    exact hTail
  by_cases hE : ∃ j ∈ indexEarlierHigh (indexCells n) i k,
      f = .fifth ∧ indexCells n j = indexExceptionCell d w
  · obtain ⟨j,hj,rfl,hEx⟩ := hE
    have hW : w%2=0 := hw
    let E := height (indexCells n j).1 (indexCells n j).2
    obtain ⟨hKE,hEH,hDet,hPivot⟩ := indexException_geometry h P hp hd w s hW hr
    change k ≤ height (indexExceptionCell d w).1 (indexExceptionCell d w).2 at hKE
    change height (indexExceptionCell d w).1 (indexExceptionCell d w).2 ≤
      height (IndexFamily.fifth.posCell d w).1 (IndexFamily.fifth.posCell d w).2 at hEH
    have h₁ : k ≤ E := by change k ≤ height (indexCells n j).1 (indexCells n j).2; rwa [hEx]
    have h₂ : E ≤ H := by
      change height (indexCells n j).1 (indexCells n j).2 ≤ height (indexCells n i).1 (indexCells n i).2
      rwa [hEx,hi]
    have hER : indexEval p e d (w,s) (indexGate (indexCells n j)) = 0 :=
      hEx.symm ▸ indexException_root h w s hW hr
    let a := E-k
    let c := H-E
    have hLen : a+c=H-k := by dsimp [a,c]; omega
    apply indexGate_charge_exception (indexCells_inj n) (indexCells_allowed n) i j (w,s)
      k a c hj (by rw [hLen]; exact Nat.add_sub_of_le hK) (Nat.add_sub_of_le h₁) hRoot hER
    · rwa [hLen]
    · rw [hsign]
      change (indexGate (indexCells n j))^2 ∣ (indexTail true k
        (height (indexCells n j).1 (indexCells n j).2-k)).det
      rw [hEx]
      exact hDet
    · intro l hL
      have hN := Finset.mem_erase.mp hL
      rcases earlier_high_pos_class .fifth h hd w s hw hs hl hr hi hN.2 with hU|⟨_,hEq⟩
      · exact hU
      · exact (hN.1 (indexCells_inj n (hEq.trans hEx.symm))).elim
    · intro S _ _ g
      rw [hsign]
      change ∃ i' j' : Fin 2, IsUnit (((indexTail true k
        (height (indexCells n j).1 (indexCells n j).2-k)).map (g.comp (indexEval p e d (w,s)))).mat i' j')
      rw [hEx]
      exact hPivot S g
  · apply indexGate_charge_short (indexCells_inj n) (indexCells_allowed n)
      i (w,s) k (H-k) (Nat.add_sub_of_le hK) hRoot hT
    intro j hj
    rcases earlier_high_pos_class f h hd w s hw hs hl hr hi hj with hU|he
    · exact hU
    · exact (hE ⟨j,hj,he⟩).elim

theorem indexSelected_negative_short {i : IndexCellNumber n} (f : IndexFamily)
    (h : IndexRootParameters p e d) (hd : 400 < d) (w : ℤ) (s : Bool)
    (hw : f.parity w) (hs : f.signOK s)
    (hl : 12*w+24 ≤ f.left*d) (hr : 12*w < f.right*d)
    (hi : indexCells n i = f.negCell d w) :
    IndexCharged (indexCells n) i p e d (w,s) := by
  let k := indexTrim (f.left*d-12*w)
  let H := height (indexCells n i).1 (indexCells n i).2
  have hRoot : indexEval p e d (w,s) (indexGate (indexCells n i)) = 0 :=
    hi.symm ▸ indexSelected_neg_root f h w s hw hs hr
  have hsign : (indexCells n i).1.positive = false := hi.symm ▸ f.negCell_sign d w
  obtain ⟨hk,hTail⟩ := indexNeg_short_tail h (by omega) f w s hw hl hr
  have hK : k ≤ H := by change k ≤ height (indexCells n i).1 (indexCells n i).2; rw [hi]; exact hk
  apply indexGate_charge_short (indexCells_inj n) (indexCells_allowed n)
    i (w,s) k (H-k) (Nat.add_sub_of_le hK) hRoot
  · rw [hsign]
    change (indexTail false k (height (indexCells n i).1 (indexCells n i).2-k)).map _ = _
    rw [hi]
    exact hTail
  · intro j hj
    have ht := (indexTrim_bounds (f.left*d-12*w) (by omega)).2
    exact earlier_high_neg_unit f h hd w s hw hs hr hi k (by omega)
      (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2

theorem indexSelected_negative_middle {i j : IndexCellNumber n} (f : IndexFamily)
    (h : IndexRootParameters p e d) (P : IndexPivotData) (hp : ¬p ∣ P.c.natAbs)
    (hd : 400 < d) (w : ℤ) (s : Bool) (hw : f.parity w) (hs : f.signOK s)
    (hl : f.left*d+24 ≤ 12*w) (hr : 12*w+24 ≤ f.right*d)
    (hi : indexCells n i = f.negCell d w) (hj : indexCells n j = f.posCell d w) :
    IndexCharged (indexCells n) i p e d (w,s) := by
  have hji := indexCells_positive_first n (hj.symm ▸ f.posCell_sign d w) (hi.symm ▸ f.negCell_sign d w)
  have hRoot : indexEval p e d (w,s) (indexGate (indexCells n i)) = 0 :=
    hi.symm ▸ indexSelected_neg_root f h w s hw hs (by omega)
  have hEarlier : indexEval p e d (w,s) (indexGate (indexCells n j)) = 0 :=
    hj.symm ▸ indexSelected_pos_root f h w s hw (by omega)
  let M := indexGateProduct (indexRootReduce p e d) (indexRootPoint p e d w s)
    (height (f.negCell d w).1 (f.negCell d w).2)
  have hh := indexMiddle_product h (by omega) f w s hw hl hr
  refine indexGate_charge_middle (indexCells_allowed n) i j hji (w,s) hRoot hEarlier ?_ M ?_ ?_ ?_
  · intro l hl'
    exact earlier_high_neg_unit f h hd w s hw hs (by omega) hi 0 (by omega) hl'
      (by unfold height; exact Nat.zero_lt_succ _)
  · rw [hi]
    exact hh.1
  · rw [hj]
    exact hh.2
  · intro S _ _ g
    rw [hj]
    exact indexMiddle_pivot h P hp hd f w s hl hr S g

end FibFrame.Gates
