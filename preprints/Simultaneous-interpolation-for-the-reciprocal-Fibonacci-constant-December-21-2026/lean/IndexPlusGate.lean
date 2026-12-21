module

public import IndexPlusLocal

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates
open Packed

variable {p e d : ℕ}

def indexPlusRem (upper : Bool) (d : ℕ) (w : ℤ) : ℤ :=
  3*w-indexPlusLeftLayer upper*d

def indexPlusCell (upper : Bool) (d : ℕ) (w : ℤ) : Cell :=
  (.sixPos,(indexPlusRem upper d w).toNat)

theorem indexPlusRem_pos (upper : Bool) (d : ℕ) (w : ℤ)
    (h : indexPlusLeft upper*d < 12*w) : 0 < indexPlusRem upper d w := by
  unfold indexPlusLeft indexPlusRem at *
  by_contra! hn
  linarith only [h,hn]

theorem indexPlusCell_allowed (upper : Bool) (d : ℕ) (w : ℤ)
    (h : indexPlusLeft upper*d < 12*w) :
    allowed (indexPlusCell upper d w).1 (indexPlusCell upper d w).2 :=
  ⟨by change 0 < (indexPlusRem upper d w).toNat; have := indexPlusRem_pos upper d w h; omega,trivial⟩

theorem indexPlusCell_span (upper : Bool) (d : ℕ) (w : ℤ)
    (h : indexPlusLeft upper*d < 12*w) :
    indexSpan (indexPlusCell upper d w) = 12*w-indexPlusLeft upper*d := by
  simp only [indexSpan,indexPlusCell,Mode.slope,Nat.reduceDiv,Nat.cast_ofNat]
  rw [Int.toNat_of_nonneg (indexPlusRem_pos upper d w h).le]
  unfold indexPlusRem indexPlusLeft
  ring

theorem indexPlus_sixPos_root (h : IndexRootParameters p e d) (upper : Bool) (w : ℤ)
    (s : Bool) (r : ℕ) (hr : 0 < r) (hw : w%2=1)
    (hR : (r:ℤ) = indexPlusRem upper d w) :
    indexEval p e d (w,s) (poly .sixPos r) = 0 := by
  apply indexRoot_of_parent (hr := ⟨hr,trivial⟩)
  · rw [indexParentEval h]
    by_cases he : 2 ∣ r
    · have hu : upper = true := by
        cases upper <;> simp [indexPlusRem,indexPlusLeftLayer] at hR ⊢; omega
      subst upper
      simp only [indexParentDegree,Mode.slope,split,minus,he,ite_true,decide_true,
        Mode.positive,Nat.reduceMul,Nat.reduceDiv]
      rw [show (6:ℕ)=2*3 by decide,indexPoint_power_even]
      apply indexZPower_eq h
      exact ⟨3,by simp [indexPlusRem,indexPlusLeftLayer] at hR; omega⟩
    · simp only [indexParentDegree,Mode.slope,split,minus,he,ite_false,decide_false,
        Mode.positive,ite_true,Bool.false_eq_true,Nat.reduceMul,Nat.reduceDiv]
      rw [show (12:ℕ)=2*6 by decide,indexPoint_power_even]
      exact indexZPower_eq h _ _ ⟨indexPlusLeftLayer upper,by
        cases upper <;> simp [indexPlusRem,indexPlusLeftLayer] at hR ⊢ <;> omega⟩
  · intro hc
    have hd := h.d_pos
    have hc₀ : r % 3 = 0 := by simpa [cut,Mode.slope] using hc
    rw [indexGateCoeffEval h]
    by_cases he : 2 ∣ r
    · have hu : upper = true := by
        cases upper <;> simp [indexPlusRem,indexPlusLeftLayer] at hR ⊢; omega
      subst upper
      simp only [step,divisor,Mode.slope,split,minus,he,hc,ite_true,decide_true,
        Mode.positive,Nat.reduceMul,Nat.reduceDiv]
      rw [show (2:ℕ)=2*1 by decide,indexPoint_power_even]
      apply indexZPower_sub_unit h
      simp only [indexPlusRem,indexPlusLeftLayer,ite_true] at hR
      apply indexNoRankBetween d 1 _ (by omega) <;> omega
    · simp only [step,divisor,Mode.slope,split,minus,he,hc,ite_true,ite_false,decide_false,
        Mode.positive,Bool.false_eq_true,Nat.reduceMul,Nat.reduceDiv]
      rw [show (4:ℕ)=2*2 by decide,indexPoint_power_even]
      apply indexZPower_sub_unit h
      cases upper
      · simp only [indexPlusRem,indexPlusLeftLayer,Bool.false_eq_true,ite_false] at hR
        apply indexNoRankBetween d 0 _ (by omega) <;> omega
      · simp only [indexPlusRem,indexPlusLeftLayer,ite_true] at hR
        apply indexNoRankBetween d 1 _ (by omega) <;> omega

theorem indexPlus_exclude_sixOther (h : IndexRootParameters p e d) (upper : Bool)
    (w : ℤ) (s : Bool) (r : ℕ) (hr : allowed .sixOther r) (hw : w%2=1)
    (hR : (r:ℤ) = indexPlusRem upper d w) :
    IsUnit (indexEval p e d (w,s) (poly .sixOther r)) := by
  have hd := h.d_pos
  have h₂ : 2 ∣ r := hr.2
  have hu : upper = true := by
    cases upper <;> simp [indexPlusRem,indexPlusLeftLayer] at hR ⊢; omega
  subst upper
  simp only [indexPlusRem,indexPlusLeftLayer,ite_true] at hR
  by_cases he : 4 ∣ r
  · apply indexEval_unit_of_parent_power w s hr 2
    rw [indexParentEval h]
    simp only [indexParentDegree,Mode.slope,split,minus,he,ite_true,decide_true,
      Mode.positive,Nat.reduceMul,Nat.reduceDiv]
    rw [← pow_mul,show (3*2:ℕ)=2*3 by decide,indexPoint_power_even,indexZPower_pow]
    apply indexZPower_sub_unit h
    apply indexNoRankBetween d 3 _ (by omega) <;> omega
  · apply indexEval_unit_of_parent_power w s hr 1
    rw [indexParentEval h]
    simp only [pow_one,indexParentDegree,Mode.slope,split,minus,he,ite_false,decide_false,
      Mode.positive,ite_true,Bool.false_eq_true,Nat.reduceMul,Nat.reduceDiv,add_zero]
    rw [show (6:ℕ)=2*3 by decide,indexPoint_power_even]
    apply indexZPower_sub_unit h
    apply indexNoRankBetween d 2 _ (by omega) <;> omega

end FibFrame.Gates
