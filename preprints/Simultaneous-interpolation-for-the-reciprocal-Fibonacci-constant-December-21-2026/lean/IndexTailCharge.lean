module

public import IndexTailBand
public import IndexHalfPivot
public import IndexSquareMiddle

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates

variable {p e d n : ℕ}

def indexTailPosCell (d : ℕ) (w : ℤ) : Cell := (.sixOther,(3*w-2*(d:ℤ)).toNat)

theorem indexTailPos_remainder (d : ℕ) (w : ℤ) (hl : 8*(d:ℤ) < 12*w) :
    ((indexTailPosCell d w).2:ℤ) = 3*w-2*(d:ℤ) := by
  exact Int.toNat_of_nonneg (by omega)

theorem indexTailPos_span (d : ℕ) (w : ℤ) (hl : 8*(d:ℤ) < 12*w) :
    indexSpan (indexTailPosCell d w) = 12*w-8*(d:ℤ) := by
  have hMode : (indexTailPosCell d w).1 = .sixOther := rfl
  simp only [indexSpan,hMode,Mode.slope,Nat.reduceDiv,Nat.cast_ofNat]
  rw [indexTailPos_remainder d w hl]
  ring

theorem indexTailPos_allowed (d : ℕ) (w : ℤ) (hl : 8*(d:ℤ) < 12*w) (hw : w%2=0) :
    allowed (indexTailPosCell d w).1 (indexTailPosCell d w).2 := by
  change 0 < (indexTailPosCell d w).2 ∧ 2 ∣ (indexTailPosCell d w).2
  have hR := indexTailPos_remainder d w hl
  omega

theorem indexTailPos_mem (n d : ℕ) (w : ℤ) (hl : 8*(d:ℤ) < 12*w) (hw : w%2=0)
    (hCap : (w:ℝ) ≤ (8:ℝ)*d/12+2*(Mode.sixOther.cutoff:ℝ)*n) : indexTailPosCell d w ∈ cells n := by
  refine mem_cells_real.mpr ⟨indexTailPos_allowed d w hl hw,?_⟩
  have hs : 4*((indexTailPosCell d w).2:ℝ) = 12*(w:ℝ)-8*(d:ℝ) := by
    have hh := indexTailPos_span d w hl
    have hMode : (indexTailPosCell d w).1 = .sixOther := rfl
    simp only [indexSpan,hMode,Mode.slope,Nat.reduceDiv,Nat.cast_ofNat] at hh
    exact_mod_cast hh
  change ((indexTailPosCell d w).2:ℝ) ≤ 6*(Mode.sixOther.cutoff:ℝ)*n
  linarith only [hs,hCap]

theorem indexTailPos_path (d : ℕ) (w : ℤ) :
    integralPath (indexTailPosCell d w).1 (indexTailPosCell d w).2 =
      integralPath (indexHalfPosCell false d w).1 (indexHalfPosCell false d w).2 := rfl

theorem indexTail_twice (h : IndexRootParameters p e d) (P : IndexPivotData)
    (hp : ¬ p ∣ P.c.natAbs) (hd : 400 < d) (w : ℤ) (s : Bool) (hw : w%2=0)
    (hHi : 12*w+24 ≤ 9*(d:ℤ))
    (hGuard : 12*w+24 ≤ 8*(d:ℤ) ∨ 8*(d:ℤ)+24 ≤ 12*w)
    (hCap : (w:ℝ) ≤ (8:ℝ)*d/12+2*(Mode.sixOther.cutoff:ℝ)*n)
    (hs : 8*(d:ℤ) < 12*w → 4 ∣ (indexTailPosCell d w).2 → s=true)
    {i : IndexCellNumber n} (hsign : (indexCells n i).1.positive = false)
    (hEarlier : ∀ j ∈ indexEarlier (indexCells n) i,
      8*(d:ℤ)-400 ≤ indexGateCenter (indexCells n j).1 (indexCells n j).2 w →
        IsUnit (indexEval p e d (w,s) (indexGate (indexCells n j))))
    (hBreak : 9*(d:ℤ)+24 ≤ 12*(w+4*(indexTailSixSplit d w:ℤ)))
    (hm' : indexTailSixSplit d w ≤ height (indexCells n i).1 (indexCells n i).2)
    (hTail : (indexTail false (indexTailSixSplit d w)
      (height (indexCells n i).1 (indexCells n i).2-indexTailSixSplit d w)).map
        (indexEval p e d (w,s)) = indexZeroBlock) :
    IndexDoubleCharged (indexCells n) i p e d (w,s) := by
  let H := height (indexCells n i).1 (indexCells n i).2
  let m := indexTailSixSplit d w
  have hTwice : IndexTwice (indexCells n) i p e d (w,s) := by
    rcases hGuard with hl|hl
    · let k := indexTrim (8*(d:ℤ)-12*w)
      have hTrim := indexTrim_bounds (8*(d:ℤ)-12*w) (by omega)
      change 48*(k:ℤ) ≤ _ ∧ _ < 48*((k:ℤ)+6) at hTrim
      have hk : k ≤ m := by omega
      refine indexTwice_short (indexCells_inj n) (indexCells_allowed n) i (w,s)
        k (m-k) (H-m) (by omega) ?_ ?_ ?_
      · intro j hj
        obtain ⟨hj₁,hj₂⟩ := Finset.mem_filter.mp hj
        have hjSign := (Finset.mem_filter.mp hj₁).2.2.trans hsign
        have hC := indexGateCenter_eq_span (indexCells n j) w
        simp only [hjSign,Bool.false_eq_true,ite_false] at hC
        have hJ := (indexSpan_height (indexCells n j)).1
        exact hEarlier j hj₁ (by omega)
      · rw [hsign,indexTail_at_reverse h]
        have hZ := indexTail_first_pair_zero h hd (w+4*(k:ℤ)) s (m-k) (by omega) (by omega)
        rw [hZ]
        simp [Block.adj,indexZeroBlock]
      · rw [hsign,Nat.add_sub_of_le hk]
        exact hTail
    · have hjm := indexTailPos_mem n d w (by omega) hw hCap
      let j := (indexOrder n).symm ⟨_,hjm⟩
      have hj : indexCells n j = indexTailPosCell d w :=
        congrArg Subtype.val ((indexOrder n).apply_symm_apply _)
      have hjs : (indexCells n j).1.positive = true := by rw [hj]; rfl
      have hji := indexCells_positive_first n hjs hsign
      let A := indexTailPosCell d w
      let K := height A.1 A.2
      let M := indexGateProduct (indexRootReduce p e d) (indexRootPoint p e d w s) m
      refine indexTwice_middle (indexCells_allowed n) i j hji (w,s) m (H-m)
        (Nat.add_sub_of_le hm') ?_ ?_ ?_ M ?_ ?_ ?_
      · rw [hsign]
        exact hTail
      · rw [hj]
        exact indexTail_sixOther_root h w s _ (indexTailPos_remainder d w (by omega))
          (indexTailPos_allowed d w (by omega) hw).1 hw (hs (by omega))
      · intro l hl'
        have hls := (Finset.mem_filter.mp hl').2.2.trans hsign
        have hC := indexGateCenter_eq_span (indexCells n l) w
        simp only [hls,Bool.false_eq_true,ite_false] at hC
        have hSp : 0 ≤ indexSpan (indexCells n l) := by unfold indexSpan; positivity
        exact hEarlier l hl' (by omega)
      · rw [hsign]
        exact indexReverse_at h (w,s) m
      · rw [hj]
        have hA := indexSpan_height A
        rw [show A = indexTailPosCell d w from rfl,indexTailPos_span d w (by omega)] at hA
        change 48*((K:ℤ)-2) ≤ _ ∧ _ < 48*((K:ℤ)-1) at hA
        change M.mul ((U true K).map (indexEval p e d (w,s))) = indexZeroBlock
        rw [indexForward_at h]
        have he := indexRootProduct_add h (w-4*(K:ℤ)) s K m
        rw [show w-4*(K:ℤ)+4*(K:ℤ)=w by ring] at he
        rw [← he]
        apply indexTail_first_pair_zero h hd _ s (K+m) (by omega)
        push_cast
        linarith only [hBreak]
      · intro S _ _ g
        rw [hj,indexTailPos_path]
        exact indexHalf_middle_pivot false h P hp hd w s (by simpa [indexHalfLeft] using hl)
          (by simpa [indexHalfRight] using hHi) S g
  apply IndexDoubleCharged.of_square
  intro A Y hA hY
  obtain ⟨Q,hQ,hYY⟩ := hTwice A Y hA hY
  exact indexLift_cancel_eval h _ hQ hYY

theorem indexTail_sixNeg_twice (h : IndexRootParameters p e d) (P : IndexPivotData)
    (hp : ¬ p ∣ P.c.natAbs) (hd : 400 < d) (w : ℤ) (hw : w%4=0)
    (hHi : 12*w+24 ≤ 9*(d:ℤ))
    (hGuard : 12*w+24 ≤ 8*(d:ℤ) ∨ 8*(d:ℤ)+24 ≤ 12*w)
    (hCap : (w:ℝ) ≤ (8:ℝ)*d/12+2*(Mode.sixOther.cutoff:ℝ)*n)
    {i : IndexCellNumber n} (hi : indexCells n i = IndexFamily.fourth.negCell d w) :
    IndexDoubleCharged (indexCells n) i p e d (w,true) := by
  obtain ⟨hBreak,hm,hTail⟩ := indexTailSix_split_last h hd w hw hHi
  exact indexTail_twice h P hp hd w true (by omega) hHi hGuard hCap (fun _ _ => rfl)
    (by rw [hi,IndexFamily.negCell_sign]) (fun _ hj hLo =>
      indexTail_six_earlier h hd w hw (by omega) hi hj hLo) hBreak
    (by simpa [hi] using hm) (by simpa [hi] using hTail)

end FibFrame.Gates
