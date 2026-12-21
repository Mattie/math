module

public import IndexRootPowers
public import IndexFamily

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates
open Packed

variable {p e d : ℕ}

theorem indexParentEval {p e d : ℕ} (h : IndexRootParameters p e d)
    (m : Mode) (r : ℕ) :
    indexRootReduce p e d (indexParentCoeff m r) =
      indexZPower p e d
        ((if m.positive then -(2*((r/split m r:ℕ):ℤ)) else 2*((r/split m r:ℕ):ℤ)) +
          if minus m r then (d:ℤ) else 0) :=
  indexRootCoeff_signed h m (minus m r) (r/split m r)

theorem indexGateCoeffEval {p e d : ℕ} (h : IndexRootParameters p e d)
    (m : Mode) (r : ℕ) :
    indexRootReduce p e d (coeff m r) =
      indexZPower p e d
        ((if m.positive then -(2*((r/divisor m r:ℕ):ℤ)) else 2*((r/divisor m r:ℕ):ℤ)) +
          if minus m r then (d:ℤ) else 0) :=
  indexRootCoeff_signed h m (minus m r) (r/divisor m r)

theorem indexCharge_sixPos (h : IndexRootParameters p e d) (w : ℤ) (s : Bool) (r : ℕ)
    (hr : 0 < r) (hR : (r:ℤ) = 3*w-d ∨ (r:ℤ) = 3*w-4*d ∧ w%2=1) :
    indexEval p e d (w,s) (poly .sixPos r) = 0 := by
  apply indexRoot_of_parent (hr := ⟨hr,trivial⟩)
  · rw [indexParentEval h]
    by_cases he : 2 ∣ r
    · simp only [indexParentDegree,Mode.slope,split,minus,he,ite_true,decide_true,
        Mode.positive,Nat.reduceMul,Nat.reduceDiv]
      rw [show (6:ℕ)=2*3 by decide,indexPoint_power_even]
      apply indexZPower_eq h
      refine ⟨1,?_⟩
      omega
    · simp only [indexParentDegree,Mode.slope,split,minus,he,ite_false,decide_false,
        Mode.positive,ite_true,Bool.false_eq_true,ite_false,Nat.reduceMul,Nat.reduceDiv]
      rw [show (12:ℕ)=2*6 by decide,indexPoint_power_even]
      apply indexZPower_eq h
      rcases hR with hR|hR
      · exact ⟨1,by omega⟩
      · exact ⟨4,by omega⟩
  · intro hc
    rw [indexGateCoeffEval h]
    have hd := h.d_pos
    have hc₀ : r % 3 = 0 := by simpa [cut,Mode.slope] using hc
    by_cases he : 2 ∣ r
    · simp only [step,divisor,Mode.slope,split,minus,he,hc,ite_true,decide_true,
        Mode.positive,Nat.reduceMul,Nat.reduceDiv]
      rw [show (2:ℕ)=2*1 by decide,indexPoint_power_even]
      apply indexZPower_sub_unit h
      apply indexNoRankBetween d 0 _ (by omega) <;> omega
    · simp only [step,divisor,Mode.slope,split,minus,he,hc,ite_true,ite_false,decide_false,
        Mode.positive,Bool.false_eq_true,ite_false,Nat.reduceMul,Nat.reduceDiv]
      rw [show (4:ℕ)=2*2 by decide,indexPoint_power_even]
      apply indexZPower_sub_unit h
      rcases hR with hR|hR
      · apply indexNoRankBetween d 0 _ (by omega) <;> omega
      · apply indexNoRankBetween d 1 _ (by omega) <;> omega

theorem indexCharge_eightPos (h : IndexRootParameters p e d) (w : ℤ) (s : Bool) (r : ℕ)
    (hr : 0 < r) (hR : (r:ℤ) = 4*w-5*d ∨ (r:ℤ) = 4*w-7*d) :
    indexEval p e d (w,s) (poly .eightPos r) = 0 := by
  apply indexRoot_of_parent (hr := ⟨hr,trivial⟩)
  · rw [indexParentEval h]
    by_cases he : 2 ∣ r
    · simp only [indexParentDegree,Mode.slope,split,minus,he,ite_true,decide_true,
        Mode.positive,Nat.reduceMul,Nat.reduceDiv]
      rw [show (8:ℕ)=2*4 by decide,indexPoint_power_even]
      apply indexZPower_eq h
      rcases hR with hR|hR
      · exact ⟨3,by omega⟩
      · exact ⟨4,by omega⟩
    · simp only [indexParentDegree,Mode.slope,split,minus,he,ite_false,decide_false,
        Mode.positive,ite_true,Bool.false_eq_true,ite_false,Nat.reduceMul,Nat.reduceDiv]
      rw [show (16:ℕ)=2*8 by decide,indexPoint_power_even]
      apply indexZPower_eq h
      rcases hR with hR|hR
      · exact ⟨5,by omega⟩
      · exact ⟨7,by omega⟩
  · simp [cut,Mode.slope]

theorem indexCharge_eightNeg (h : IndexRootParameters p e d) (w : ℤ) (s : Bool) (r : ℕ)
    (hr : 0 < r) (hR : (r:ℤ) = 2*d-4*w ∨ (r:ℤ) = 6*d-4*w) :
    indexEval p e d (w,s) (poly .eightNeg r) = 0 := by
  have he : 2 ∣ r := by rcases hR with hR|hR <;> omega
  apply indexRoot_of_parent (hr := ⟨hr,he⟩)
  · rw [indexParentEval h]
    by_cases h₄ : 4 ∣ r
    · simp only [indexParentDegree,Mode.slope,split,minus,h₄,ite_true,decide_true,
        Mode.positive,Bool.false_eq_true,ite_false,Nat.reduceMul,Nat.reduceDiv]
      rw [show (4:ℕ)=2*2 by decide,indexPoint_power_even]
      apply indexZPower_eq h
      rcases hR with hR|hR
      · exact ⟨1,by omega⟩
      · exact ⟨2,by omega⟩
    · simp only [indexParentDegree,Mode.slope,split,minus,h₄,ite_false,decide_false,
        Mode.positive,Bool.false_eq_true,Nat.reduceMul,Nat.reduceDiv]
      rw [show (8:ℕ)=2*4 by decide,indexPoint_power_even]
      apply indexZPower_eq h
      rcases hR with hR|hR
      · exact ⟨1,by omega⟩
      · exact ⟨3,by omega⟩
  · simp [cut,Mode.slope]

theorem indexCharge_sixNeg (h : IndexRootParameters p e d) (w : ℤ) (r : ℕ)
    (hr : 0 < r) (hR : (r:ℤ)=4*d-3*w) (hw : w%4=0) :
    indexEval p e d (w,true) (poly .sixNeg r) = 0 := by
  have he : 4 ∣ r := by omega
  apply indexRoot_of_parent (hr := ⟨hr,he⟩)
  · rw [indexParentEval h]
    simp only [indexParentDegree,Mode.slope,split,minus,ite_false,Mode.positive,Bool.false_eq_true,
      Nat.reduceMul,Nat.reduceDiv,add_zero]
    rw [indexPoint_power (j:=3*(w/2)) _ _ _ (by omega)]
    simp only [Bool.not_true,Bool.false_and,signed,Bool.false_eq_true,ite_false]
    exact indexZPower_eq h _ _ ⟨1,by omega⟩
  · intro hc
    rw [indexGateCoeffEval h]
    have hd := h.d_pos
    have hc₀ : r % 3 = 0 := by simpa [cut,Mode.slope] using hc
    simp only [step,divisor,Mode.slope,split,minus,hc,ite_true,ite_false,Mode.positive,
      Bool.false_eq_true,Nat.reduceMul,Nat.reduceDiv,add_zero]
    rw [indexPoint_power (j:=w/2) _ _ _ (by omega)]
    simp only [Bool.not_true,Bool.false_and,signed,Bool.false_eq_true,ite_false]
    apply indexZPower_sub_unit h
    apply indexNoRankBetween d 0 _ (by omega) <;> omega

theorem indexCharge_one (h : IndexRootParameters p e d) (w : ℤ) (s : Bool) (r : ℕ)
    (hr : 0 < r) (pos : Bool)
    (hR : (2*(r:ℤ)) = if pos then w-2*d else 2*d-w) :
    indexEval p e d (w,s) (poly (if pos then .onePos else .oneNeg) r) = 0 := by
  cases pos <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hR ⊢ <;>
    apply indexRoot_of_parent (hr := ⟨hr,trivial⟩)
  · rw [indexParentEval h]
    simp only [indexParentDegree,Mode.slope,split,minus,ite_false,Mode.positive,Bool.false_eq_true,
      mul_one,Nat.div_one,add_zero]
    rw [show (2:ℕ)=2*1 by decide,indexPoint_power_even]
    exact indexZPower_eq h _ _ ⟨1,by omega⟩
  · simp [cut,Mode.slope]
  · rw [indexParentEval h]
    simp only [indexParentDegree,Mode.slope,split,minus,ite_false,ite_true,Mode.positive,
      Bool.false_eq_true,mul_one,Nat.div_one,add_zero]
    rw [show (2:ℕ)=2*1 by decide,indexPoint_power_even]
    exact indexZPower_eq h _ _ ⟨1,by omega⟩
  · simp [cut,Mode.slope]

end FibFrame.Gates
