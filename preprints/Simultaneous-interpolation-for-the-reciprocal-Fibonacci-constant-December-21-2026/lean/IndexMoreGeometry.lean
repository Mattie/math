module

public import IndexHalfCharge

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates

variable {p e d : ℕ}

def indexMoreStart (rev : Bool) : ℤ := if rev then -16 else -4
def indexMoreTrim (rev : Bool) (d : ℕ) (w : ℤ) : ℕ := indexTrim (indexMoreStart rev*d-12*w)
def indexMoreIntermediate (rev : Bool) : ℤ := if rev then -2 else 2
def indexMoreEarlierCell (rev : Bool) (d : ℕ) (w : ℤ) : Cell :=
  (.eightNeg,(indexMoreIntermediate rev*d-4*w).toNat)

def indexMoreSplit (C w : ℤ) : ℕ := ((C-12*w+47)/48).toNat

private theorem indexMore_split_bounds (C w : ℤ) (h : 12*w ≤ C) :
    C ≤ 12*(w+4*(indexMoreSplit C w:ℤ)) ∧ 12*(w+4*(indexMoreSplit C w:ℤ)) ≤ C+47 := by
  have H : 0 ≤ (C-12*w+47)/48 := by omega
  have hh := Int.toNat_of_nonneg H
  unfold indexMoreSplit
  omega

private theorem indexMore_regular_pair (rev : Bool) (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hw : w%2=1) (H : ℕ)
    (hLo : 12*w+24 ≤ (if rev then (-8:ℤ) else 4)*d)
    (hHi : (if rev then (-6:ℤ) else 6)*d+24 ≤ 12*(w+4*(H:ℤ))) :
    indexGateProduct (indexRootReduce p e d) (indexRootPoint p e d w s) H = indexZeroBlock := by
  cases rev
  · obtain ⟨k,r,hkr,hPr⟩ := IndexFamily.firstOdd.contains_pair d H w (by omega) hLo hHi hw
    exact indexRootProduct_slice h (by omega) w s k r H hkr hPr
  · let W := w+2*(d:ℤ)
    have hl : 12*W+24 ≤ IndexFamily.third.left*d := by simp [W,IndexFamily.left] at hLo ⊢; omega
    have hh : IndexFamily.third.right*d+24 ≤ 12*(W+4*(H:ℤ)) := by simp [W,IndexFamily.right] at hHi ⊢; omega
    have hW : IndexFamily.third.parity W := by change W%2=1; dsimp [W]; omega
    obtain ⟨k,r,hkr,hPr⟩ := IndexFamily.third.contains_pair d H W (by omega) hl hh hW
    have hZ := indexRootProduct_slice h (by omega) W (!s) k r H hkr hPr
    rwa [show indexRootPoint p e d W (!s) = _ from indexOrigin_shift h w s] at hZ

private theorem indexMore_first_pair (rev : Bool) (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hw : w%2=1) (H : ℕ)
    (hLo : 12*w+24 ≤ indexMoreStart rev*d)
    (hHi : (if rev then (-15:ℤ) else -3)*d+24 ≤ 12*(w+4*(H:ℤ))) :
    indexGateProduct (indexRootReduce p e d) (indexRootPoint p e d w s) H = indexZeroBlock := by
  cases rev
  · exact indexHalf_pair_zero true h hd w s hw H hLo hHi
  · let W := w+2*(d:ℤ)
    have hl : 12*W+24 ≤ indexHalfLeft false*d := by simp [W,indexHalfLeft,indexMoreStart] at hLo ⊢; omega
    have hh : indexHalfRight false*d+24 ≤ 12*(W+4*(H:ℤ)) := by simp [W,indexHalfRight] at hHi ⊢; omega
    have hZ := indexHalf_pair_zero false h hd W (!s) (by dsimp [W]; omega) H hl hh
    rwa [show indexRootPoint p e d W (!s) = _ from indexOrigin_shift h w s] at hZ

theorem indexMore_four_tails (rev : Bool) (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hw : w%2=1) (hLo : 12*w+24 ≤ indexMoreStart rev*d) :
    let B := (indexHalfFamily rev).negCell d w
    let H := height B.1 B.2
    let k := indexMoreTrim rev d w
    ∃ a b c t : ℕ, k+a+b+c+t = H ∧
      (indexTail false k a).map (indexEval p e d (w,s)) = indexZeroBlock ∧
      (indexTail false (k+a) b).map (indexEval p e d (w,s)) = indexZeroBlock ∧
      (indexTail false (k+a+b) c).map (indexEval p e d (w,s)) = indexZeroBlock ∧
      (indexTail false (k+a+b+c) t).map (indexEval p e d (w,s)) = indexZeroBlock := by
  dsimp only
  let B := (indexHalfFamily rev).negCell d w
  let H := height B.1 B.2
  let k := indexMoreTrim rev d w
  let m₁ := indexMoreSplit ((if rev then (-12:ℤ) else 0)*d) w
  let m₂ := indexMoreSplit ((if rev then (-5:ℤ) else 7)*d) w
  let m₃ := indexHalfSplit rev d w
  have hK := indexTrim_bounds (indexMoreStart rev*d-12*w) (by omega)
  change 48*(k:ℤ) ≤ _ ∧ _ < 48*((k:ℤ)+6) at hK
  have h₁ := indexMore_split_bounds ((if rev then (-12:ℤ) else 0)*d) w (by
    cases rev <;> simp [indexMoreStart] at hLo ⊢ <;> omega)
  have h₂ := indexMore_split_bounds ((if rev then (-5:ℤ) else 7)*d) w (by
    cases rev <;> simp [indexMoreStart] at hLo ⊢ <;> omega)
  change _ ≤ 12*(w+4*(m₁:ℤ)) ∧ 12*(w+4*(m₁:ℤ)) ≤ _ at h₁
  change _ ≤ 12*(w+4*(m₂:ℤ)) ∧ 12*(w+4*(m₂:ℤ)) ≤ _ at h₂
  have hHi : 12*w+24 ≤ indexHalfRight rev*d := by
    cases rev <;> norm_num [indexMoreStart,indexHalfRight] at hLo ⊢ <;> omega
  have h₃ := (indexHalf_split_room rev d w hHi hd).1
  change _ ≤ 12*(w+4*(m₃:ℤ)) at h₃
  have hk1 : k ≤ m₁ := by
    cases rev <;> norm_num [indexMoreStart] at hK h₁ <;> omega
  have h12 : m₁ ≤ m₂ := by cases rev <;> norm_num at h₁ h₂ <;> omega
  have h23 : m₂ ≤ m₃ := by cases rev <;> norm_num [indexHalfRight] at h₂ h₃ <;> omega
  obtain ⟨h3H,hT⟩ := indexHalf_split_last rev h hd w s hw hHi
  change m₃ ≤ H at h3H
  let a := m₁-k
  let b := m₂-m₁
  let c := m₃-m₂
  let t := H-m₃
  have ha : k+a=m₁ := Nat.add_sub_of_le hk1
  have hb : m₁+b=m₂ := Nat.add_sub_of_le h12
  have hc : m₂+c=m₃ := Nat.add_sub_of_le h23
  refine ⟨a,b,c,t,by rw [ha,hb,hc,Nat.add_sub_of_le h3H],?_,?_,?_,?_⟩
  · rw [indexTail_at_reverse h]
    have hZ := indexMore_first_pair rev h hd (w+4*(k:ℤ)) s (by omega) a
      (by omega) (by cases rev <;> norm_num at h₁ ⊢ <;> dsimp [a] <;> omega)
    rw [hZ]
    simp [indexZeroBlock,Block.adj]
  · rw [ha,indexTail_at_reverse h]
    have hZ := indexMore_regular_pair rev h hd (w+4*(m₁:ℤ)) s (by omega) b
      (by cases rev <;> norm_num at h₁ ⊢ <;> omega)
      (by cases rev <;> norm_num at h₂ ⊢ <;> dsimp [b] <;> omega)
    rw [hZ]
    simp [indexZeroBlock,Block.adj]
  · rw [ha,hb,indexTail_at_reverse h]
    have hZ := indexHalf_pair_zero rev h hd (w+4*(m₂:ℤ)) s (by omega) c
      (by cases rev <;> norm_num [indexHalfLeft] at h₂ ⊢ <;> omega)
      (by dsimp [c]; omega)
    rw [hZ]
    simp [indexZeroBlock,Block.adj]
  · rw [ha,hb,hc]
    exact hT

end FibFrame.Gates
