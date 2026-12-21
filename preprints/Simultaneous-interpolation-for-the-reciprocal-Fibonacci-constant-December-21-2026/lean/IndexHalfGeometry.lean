module

public import IndexOriginNegative

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates

variable {p e d n : ℕ}

/-- The translated pair lies before the first-half target. -/
def indexHalfLeft (rev : Bool) : ℤ := if rev then -4 else 8
def indexHalfRight (rev : Bool) : ℤ := if rev then -3 else 9
def indexHalfBreak (rev : Bool) : ℤ := if rev then 0 else 12
def indexHalfFamily (rev : Bool) : IndexFamily := if rev then .firstOdd else .third

def indexHalfAnchor (rev : Bool) (d : ℕ) (w : ℤ) : ℤ := if rev then w+2*d else w

def indexHalfPosCell (rev : Bool) (d : ℕ) (w : ℤ) : Cell :=
  indexPlusCell rev d (indexHalfAnchor rev d w)

def indexHalfSplit (rev : Bool) (d : ℕ) (w : ℤ) : ℕ :=
  ((indexHalfBreak rev*d-12*w+47)/48).toNat

theorem indexHalf_split_room (rev : Bool) (d : ℕ) (w : ℤ)
    (hHi : 12*w+24 ≤ indexHalfRight rev*d) (hd : 400 < d) :
    indexHalfRight rev*d+24 ≤ 12*(w+4*(indexHalfSplit rev d w:ℤ)) ∧
      12*(w+4*(indexHalfSplit rev d w:ℤ))+24 ≤ (indexHalfFamily rev).left*d := by
  have hh : 0 ≤ (indexHalfBreak rev*d-12*w+47)/48 := by
    cases rev <;> simp [indexHalfBreak,indexHalfRight] at hHi ⊢ <;> omega
  have hS := Int.toNat_of_nonneg hh
  cases rev <;> simp [indexHalfSplit,indexHalfFamily,IndexFamily.left,indexHalfBreak,indexHalfRight] at hS ⊢ <;> omega

theorem indexHalf_split_last (rev : Bool) (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hw : w%2=1) (hHi : 12*w+24 ≤ indexHalfRight rev*d) :
    let f := indexHalfFamily rev
    let H := height (f.negCell d w).1 (f.negCell d w).2
    let m := indexHalfSplit rev d w
    m ≤ H ∧ (indexTail false m (H-m)).map (indexEval p e d (w,s)) = indexZeroBlock := by
  dsimp only
  let f := indexHalfFamily rev
  let H := height (f.negCell d w).1 (f.negCell d w).2
  let m := indexHalfSplit rev d w
  have hParity : f.parity w := by cases rev <;> exact hw
  have hR : 12*w < f.right*d := by
    cases rev <;> simp [f,indexHalfFamily,indexHalfRight,IndexFamily.right] at hHi ⊢ <;> omega
  have hS := indexSpan_height (f.negCell d w)
  rw [indexSpan_negCell f d w hR hParity] at hS
  change 48*((H:ℤ)-2) ≤ _ ∧ _ < 48*((H:ℤ)-1) at hS
  have hRoom : 12*(w+4*(m:ℤ))+24 ≤ f.left*d := (indexHalf_split_room rev d w hHi hd).2
  have hLR := f.left_lt_right d h.d_pos
  have hm : m ≤ H := by omega
  refine ⟨hm,?_⟩
  let W := w+4*(m:ℤ)
  have hP : f.parity W := (f.parity_shift w (m:ℤ)).mpr hParity
  obtain ⟨k,r,hkr,hPair⟩ := f.contains_pair d (H-m) W (by omega) hRoom
    (by dsimp [W]; omega) hP
  exact indexTail_root_zero h (by omega) (w,s) false m (H-m) k r hkr hPair

theorem indexHalf_pair_zero (rev : Bool) (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hw : w%2=1) (H : ℕ)
    (hLo : 12*w+24 ≤ indexHalfLeft rev*d)
    (hHi : indexHalfRight rev*d+24 ≤ 12*(w+4*(H:ℤ))) :
    indexGateProduct (indexRootReduce p e d) (indexRootPoint p e d w s) H = indexZeroBlock := by
  cases rev
  · obtain ⟨k,r,hkr,hP⟩ := indexPlus_contains_pair false d H w (by omega) hLo hHi hw
    exact indexRootPlus_slice h (by omega) false w s k r H hkr hP
  · let W := w+2*(d:ℤ)
    have h₀ : 12*W+24 ≤ indexPlusLeft true*d := by
      simp [W,indexPlusLeft,indexPlusLeftLayer,indexHalfLeft] at hLo ⊢; omega
    have h₁ : indexPlusRight true*d+24 ≤ 12*(W+4*(H:ℤ)) := by
      simp [W,indexPlusRight,indexPlusRightLayer,indexHalfRight] at hHi ⊢; omega
    obtain ⟨k,r,hkr,hP⟩ := indexPlus_contains_pair true d H W (by omega) h₀ h₁ (by dsimp [W]; omega)
    have hZ := indexRootPlus_slice h (by omega) true W (!s) k r H hkr hP
    rwa [show indexRootPoint p e d W (!s) = _ from indexOrigin_shift h w s] at hZ

theorem indexHalf_pos_span (rev : Bool) (d : ℕ) (w : ℤ)
    (hLo : indexHalfLeft rev*d < 12*w) :
    indexSpan (indexHalfPosCell rev d w) = 12*w-indexHalfLeft rev*d := by
  cases rev <;> unfold indexHalfPosCell <;>
    rw [indexPlusCell_span _ _ _ (by
      simp [indexHalfAnchor,indexPlusLeft,indexPlusLeftLayer,indexHalfLeft] at hLo ⊢; omega)] <;>
    simp [indexHalfAnchor,indexPlusLeft,indexPlusLeftLayer,indexHalfLeft]; ring

theorem indexHalf_pos_gate (rev : Bool) (h : IndexRootParameters p e d)
    (w : ℤ) (s : Bool) (hw : w%2=1) (hLo : indexHalfLeft rev*d < 12*w) :
    indexEval p e d (w,s) (indexGate (indexHalfPosCell rev d w)) = 0 := by
  have hL : indexPlusLeft rev*d < 12*indexHalfAnchor rev d w := by
    cases rev <;> simp [indexHalfAnchor,indexPlusLeft,indexPlusLeftLayer,indexHalfLeft] at hLo ⊢ <;> omega
  have hW : indexHalfAnchor rev d w % 2=1 := by cases rev <;> simp [indexHalfAnchor] <;> omega
  have ht := indexPlus_sixPos_root h rev (indexHalfAnchor rev d w)
    (if rev then !s else s) _ (indexPlusCell_allowed rev d _ hL).1 hW
    (Int.toNat_of_nonneg (indexPlusRem_pos rev d _ hL).le)
  cases rev
  · exact ht
  · change indexEval p e d (w+2*d,!s) _ = 0 at ht
    rw [indexOrigin_shift_eval h] at ht
    exact ht

theorem indexHalf_pos_mem (rev : Bool) (n d : ℕ) (w : ℤ)
    (hLo : indexHalfLeft rev*d < 12*w)
    (hCap : (w:ℝ) ≤ (indexHalfLeft rev:ℝ)*d/12+2*(Mode.sixPos.cutoff:ℝ)*n) :
    indexHalfPosCell rev d w ∈ cells n := by
  have hL : indexPlusLeft rev*d < 12*indexHalfAnchor rev d w := by
    cases rev <;> simp [indexHalfAnchor,indexPlusLeft,indexPlusLeftLayer,indexHalfLeft] at hLo ⊢ <;> omega
  refine mem_cells_real.mpr ⟨indexPlusCell_allowed rev d _ hL,?_⟩
  have hS := indexHalf_pos_span rev d w hLo
  have hh : 4*((indexHalfPosCell rev d w).2:ℝ) = 12*(w:ℝ)-(indexHalfLeft rev:ℝ)*d := by
    have hMode : (indexHalfPosCell rev d w).1 = .sixPos := rfl
    simp only [indexSpan,hMode,Mode.slope,Nat.reduceDiv,Nat.cast_ofNat] at hS
    exact_mod_cast hS
  change ((indexHalfPosCell rev d w).2:ℝ) ≤ 6*(Mode.sixPos.cutoff:ℝ)*n
  linarith only [hCap,hh]

end FibFrame.Gates
