module

public import IndexHalfBand
public import IndexHalfPivot

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates

variable {p e d n : ℕ}

theorem indexHalf_double (rev : Bool) (h : IndexRootParameters p e d) (P : IndexPivotData)
    (hp : ¬ p ∣ P.c.natAbs) (hd : 400 < d) (w : ℤ) (s : Bool) (hw : w%2=1)
    (hHi : 12*w+24 ≤ indexHalfRight rev*d)
    (hGuard : 12*w+24 ≤ indexHalfLeft rev*d ∨ indexHalfLeft rev*d+24 ≤ 12*w)
    (hCap : (w:ℝ) ≤ (indexHalfLeft rev:ℝ)*d/12+2*(Mode.sixPos.cutoff:ℝ)*n)
    {i : IndexCellNumber n} (hi : indexCells n i = (indexHalfFamily rev).negCell d w) :
    IndexDoubleCharged (indexCells n) i p e d (w,s) := by
  let f := indexHalfFamily rev
  let H := height (indexCells n i).1 (indexCells n i).2
  let m := indexHalfSplit rev d w
  have hsign : (indexCells n i).1.positive = false := by rw [hi,IndexFamily.negCell_sign]
  have hR : 12*w < f.right*d := by
    cases rev <;> simp [f,indexHalfFamily,indexHalfRight,IndexFamily.right] at hHi ⊢ <;> omega
  have hBreak : indexHalfRight rev*d+24 ≤ 12*(w+4*(m:ℤ)) :=
    (indexHalf_split_room rev d w hHi hd).1
  obtain ⟨hm,hTail⟩ := indexHalf_split_last rev h hd w s hw hHi
  have hm' : m ≤ H := by simpa [H,hi] using hm
  have hTwice : IndexTwice (indexCells n) i p e d (w,s) := by
    rcases hGuard with hl|hl
    · let k := indexTrim (indexHalfLeft rev*d-12*w)
      have hTrim := indexTrim_bounds (indexHalfLeft rev*d-12*w) (by omega)
      change 48*(k:ℤ) ≤ _ ∧ _ < 48*((k:ℤ)+6) at hTrim
      have hBetween : indexHalfLeft rev*d < indexHalfRight rev*d := by cases rev <;> simp [indexHalfLeft,indexHalfRight] <;> omega
      have hk : k ≤ m := by omega
      refine indexTwice_short (indexCells_inj n) (indexCells_allowed n) i (w,s)
        k (m-k) (H-m) (by omega) ?_ ?_ ?_
      · intro j hj
        obtain ⟨hj₁,hj₂⟩ := Finset.mem_filter.mp hj
        have hjSign := (Finset.mem_filter.mp hj₁).2.2.trans hsign
        have hC := indexGateCenter_eq_span (indexCells n j) w
        simp only [hjSign,Bool.false_eq_true,ite_false] at hC
        have hJ := (indexSpan_height (indexCells n j)).1
        exact indexHalf_earlier rev h hd w s hw hR hi hj₁ (by omega)
      · rw [hsign,indexTail_at_reverse h]
        have hZ := indexHalf_pair_zero rev h hd (w+4*(k:ℤ)) s (by omega) (m-k)
          (by omega) (by omega)
        rw [hZ]
        simp [Block.adj,indexZeroBlock]
      · rw [hsign,Nat.add_sub_of_le hk]
        simpa [H,hi] using hTail
    · have hjm := indexHalf_pos_mem rev n d w (by omega) hCap
      let j := (indexOrder n).symm ⟨_,hjm⟩
      have hj : indexCells n j = indexHalfPosCell rev d w :=
        congrArg Subtype.val ((indexOrder n).apply_symm_apply _)
      have hjs : (indexCells n j).1.positive = true := by rw [hj]; rfl
      have hji := indexCells_positive_first n hjs hsign
      let A := indexHalfPosCell rev d w
      let K := height A.1 A.2
      let M := indexGateProduct (indexRootReduce p e d) (indexRootPoint p e d w s) m
      refine indexTwice_middle (indexCells_allowed n) i j hji (w,s) m (H-m)
        (Nat.add_sub_of_le hm') ?_ ?_ ?_ M ?_ ?_ ?_
      · rw [hsign]
        simpa [H,hi] using hTail
      · rw [hj]
        exact indexHalf_pos_gate rev h w s hw (by omega)
      · intro l hl'
        have hls := (Finset.mem_filter.mp hl').2.2.trans hsign
        have hC := indexGateCenter_eq_span (indexCells n l) w
        simp only [hls,Bool.false_eq_true,ite_false] at hC
        have hSp : 0 ≤ indexSpan (indexCells n l) := by unfold indexSpan; positivity
        exact indexHalf_earlier rev h hd w s hw hR hi hl' (by omega)
      · rw [hsign]
        exact indexReverse_at h (w,s) m
      · rw [hj]
        have hA := indexSpan_height A
        rw [show A = indexHalfPosCell rev d w from rfl,indexHalf_pos_span rev d w (by omega)] at hA
        change 48*((K:ℤ)-2) ≤ _ ∧ _ < 48*((K:ℤ)-1) at hA
        change M.mul ((U true K).map (indexEval p e d (w,s))) = indexZeroBlock
        rw [indexForward_at h]
        have he := indexRootProduct_add h (w-4*(K:ℤ)) s K m
        rw [show w-4*(K:ℤ)+4*(K:ℤ)=w by ring] at he
        rw [← he]
        apply indexHalf_pair_zero rev h hd _ s (by omega) (K+m) (by omega)
        push_cast
        linarith only [hBreak]
      · intro S _ _ g
        rw [hj]
        exact indexHalf_middle_pivot rev h P hp hd w s hl hHi S g
  apply IndexDoubleCharged.of_square
  intro A Y hA hY
  obtain ⟨Q,hQ,hYY⟩ := hTwice A Y hA hY
  exact indexLift_cancel_eval h _ hQ hYY

theorem indexHalf_third_twice (h : IndexRootParameters p e d) (P : IndexPivotData)
    (hp : ¬ p ∣ P.c.natAbs) (hd : 400 < d) (w : ℤ) (s : Bool) (hw : w%2=1)
    (hHi : 12*w+24 ≤ 9*(d:ℤ))
    (hGuard : 12*w+24 ≤ 8*(d:ℤ) ∨ 8*(d:ℤ)+24 ≤ 12*w)
    (hCap : (w:ℝ) ≤ 8*(d:ℝ)/12+2*(Mode.sixPos.cutoff:ℝ)*n)
    {i : IndexCellNumber n} (hi : indexCells n i = IndexFamily.third.negCell d w) :
    IndexDoubleCharged (indexCells n) i p e d (w,s) :=
  indexHalf_double false h P hp hd w s hw hHi hGuard (by simpa [indexHalfLeft] using hCap) hi

theorem indexHalf_first_twice (h : IndexRootParameters p e d) (P : IndexPivotData)
    (hp : ¬ p ∣ P.c.natAbs) (hd : 400 < d) (w : ℤ) (s : Bool) (hw : w%2=1)
    (hHi : 12*w+24 ≤ -3*(d:ℤ))
    (hGuard : 12*w+24 ≤ -4*(d:ℤ) ∨ -4*(d:ℤ)+24 ≤ 12*w)
    (hCap : (w:ℝ) ≤ -4*(d:ℝ)/12+2*(Mode.sixPos.cutoff:ℝ)*n)
    {i : IndexCellNumber n} (hi : indexCells n i = IndexFamily.firstOdd.negCell d w) :
    IndexDoubleCharged (indexCells n) i p e d (w,s) :=
  indexHalf_double true h P hp hd w s hw hHi hGuard (by simpa [indexHalfLeft] using hCap) hi

end FibFrame.Gates
