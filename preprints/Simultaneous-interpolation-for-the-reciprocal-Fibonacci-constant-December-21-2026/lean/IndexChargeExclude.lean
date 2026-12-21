module

public import IndexChargeRoot

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass FibonacciSample
namespace FibFrame.Gates

variable {p e d : ℕ}

theorem indexEval_unit_of_parent_power (w : ℤ) (s : Bool)
    {m : Mode} {r : ℕ} (hr : allowed m r) (k : ℕ)
    (hu : IsUnit (((indexRootPoint p e d w s : IndexRootRing p e d)^(indexParentDegree m r))^k -
      (indexRootReduce p e d (indexParentCoeff m r))^k)) :
    IsUnit (indexEval p e d (w,s) (poly m r)) := by
  apply indexUnit_of_fields
  intro K _ f hz
  have hR : (poly m r).eval₂ (f.comp (indexRootReduce p e d)) (f (indexRootPoint p e d w s)) = 0 := by
    rw [← hom_eval₂]
    exact hz
  have hh := indexParent_of_root _ _ hr hR
  have hu' := hu.map f
  simp only [RingHom.comp_apply] at hh
  simp only [map_sub,map_pow] at hu'
  exact hu'.ne_zero (by rw [hh,sub_self])

theorem indexZPower_pow (p e d : ℕ) (u : ℤ) (k : ℕ) :
    indexZPower p e d u ^ k = indexZPower p e d (u*(k:ℤ)) := by
  unfold indexZPower
  rw [← Units.val_pow_eq_pow_val,← zpow_natCast,← zpow_mul]

theorem indexExclude_eightPos (h : IndexRootParameters p e d) (w l : ℤ) (s : Bool) (r : ℕ)
    (hr : 0 < r) (he : 2 ∣ r) (hl : l=2 ∨ l=6 ∨ l=8) (hR : (r:ℤ)=4*w-l*d) :
    IsUnit (indexEval p e d (w,s) (poly .eightPos r)) := by
  apply indexEval_unit_of_parent_power w s (hr := ⟨hr,trivial⟩) 1
  simp only [pow_one,indexParentDegree,Mode.slope,split,he,ite_true,Nat.reduceMul,Nat.reduceDiv]
  rw [show (8:ℕ)=2*4 by decide,indexPoint_power_even,indexParentEval h]
  simp only [Mode.positive,split,minus,he,ite_true,decide_true]
  apply indexZPower_sub_unit h
  have hd := h.d_pos
  rcases hl with rfl|rfl|rfl
  · apply indexNoRankBetween d 1 _ (by omega) <;> omega
  · apply indexNoRankBetween d 3 _ (by omega) <;> omega
  · apply indexNoRankBetween d 4 _ (by omega) <;> omega

theorem indexExclude_eightNeg (h : IndexRootParameters p e d) (w l : ℤ) (s : Bool) (r : ℕ)
    (hr : allowed .eightNeg r) (hl : l=5 ∨ l=7) (hR : (r:ℤ)=l*d-4*w) :
    IsUnit (indexEval p e d (w,s) (poly .eightNeg r)) := by
  have hd := h.d_pos
  have h₂ := hr.2
  by_cases he : 4 ∣ r
  · apply indexEval_unit_of_parent_power w s hr 2
    rw [indexParentEval h]
    simp only [indexParentDegree,Mode.slope,split,minus,he,ite_true,decide_true,
      Mode.positive,Bool.false_eq_true,ite_false,Nat.reduceMul,Nat.reduceDiv]
    rw [← pow_mul,show (4*2:ℕ)=2*4 by decide,indexPoint_power_even,indexZPower_pow]
    apply indexZPower_sub_unit h
    rcases hl with rfl|rfl
    · apply indexNoRankBetween d 3 _ (by omega) <;> omega
    · apply indexNoRankBetween d 4 _ (by omega) <;> omega
  · apply indexEval_unit_of_parent_power w s hr 1
    rw [indexParentEval h]
    simp only [pow_one,indexParentDegree,Mode.slope,split,minus,he,ite_false,decide_false,
      Mode.positive,Bool.false_eq_true,Nat.reduceMul,Nat.reduceDiv,add_zero]
    rw [show (8:ℕ)=2*4 by decide,indexPoint_power_even]
    apply indexZPower_sub_unit h
    rcases hl with rfl|rfl
    · apply indexNoRankBetween d 2 _ (by omega) <;> omega
    · apply indexNoRankBetween d 3 _ (by omega) <;> omega

theorem indexExclude_sixNeg_first (h : IndexRootParameters p e d) (w : ℤ) (s : Bool) (r : ℕ)
    (hr : allowed .sixNeg r) (hR : (r:ℤ)=d-3*w) :
    IsUnit (indexEval p e d (w,s) (poly .sixNeg r)) := by
  apply indexEval_unit_of_parent_power w s hr 2
  rw [indexParentEval h]
  simp only [indexParentDegree,Mode.slope,split,minus,ite_false,Mode.positive,Bool.false_eq_true,
    Nat.reduceMul,Nat.reduceDiv,add_zero]
  rw [← pow_mul,show (3*2:ℕ)=2*3 by decide,indexPoint_power_even,indexZPower_pow]
  apply indexZPower_sub_unit h
  have h₄ := hr.2
  have hd := h.d_pos
  apply indexNoRankBetween d 0 _ (by omega) <;> omega

theorem indexExclude_sixPos (h : IndexRootParameters p e d) (w l : ℤ) (s : Bool) (r : ℕ)
    (hr : 0 < r) (he : 2 ∣ r) (hl : l=4 ∨ l=6) (hR : (r:ℤ)=3*w-l*d) :
    IsUnit (indexEval p e d (w,s) (poly .sixPos r)) := by
  apply indexEval_unit_of_parent_power w s (hr := ⟨hr,trivial⟩) 1
  rw [indexParentEval h]
  simp only [pow_one,indexParentDegree,Mode.slope,split,minus,he,ite_true,decide_true,
    Mode.positive,Nat.reduceMul,Nat.reduceDiv]
  rw [show (6:ℕ)=2*3 by decide,indexPoint_power_even]
  apply indexZPower_sub_unit h
  have hd := h.d_pos
  rcases hl with rfl|rfl
  · apply indexNoRankBetween d 2 _ (by omega) <;> omega
  · apply indexNoRankBetween d 3 _ (by omega) <;> omega

theorem indexExclude_sixOther_first (h : IndexRootParameters p e d) (w : ℤ) (s : Bool) (r : ℕ)
    (hr : allowed .sixOther r) (hR : (r:ℤ)=3*w-d) :
    IsUnit (indexEval p e d (w,s) (poly .sixOther r)) := by
  have hd := h.d_pos
  have h₂ := hr.2
  by_cases he : 4 ∣ r
  · apply indexEval_unit_of_parent_power w s hr 2
    rw [indexParentEval h]
    simp only [indexParentDegree,Mode.slope,split,minus,he,ite_true,decide_true,
      Mode.positive,Nat.reduceMul,Nat.reduceDiv]
    rw [← pow_mul,show (3*2:ℕ)=2*3 by decide,indexPoint_power_even,indexZPower_pow]
    apply indexZPower_sub_unit h
    apply indexNoRankBetween d 1 _ (by omega) <;> omega
  · apply indexEval_unit_of_parent_power w s hr 1
    rw [indexParentEval h]
    simp only [pow_one,indexParentDegree,Mode.slope,split,minus,he,ite_false,decide_false,
      Mode.positive,ite_true,Bool.false_eq_true,Nat.reduceMul,Nat.reduceDiv,add_zero]
    rw [show (6:ℕ)=2*3 by decide,indexPoint_power_even]
    apply indexZPower_sub_unit h
    apply indexNoRankBetween d 0 _ (by omega) <;> omega

theorem indexExclude_sixOther_fourth (h : IndexRootParameters p e d) (w : ℤ) (r : ℕ)
    (hr : allowed .sixOther r) (hR : (r:ℤ)=3*w-4*d) (hw : w%4=0) :
    IsUnit (indexEval p e d (w,true) (poly .sixOther r)) := by
  have he : 4 ∣ r := by omega
  apply indexEval_unit_of_parent_power w true hr 1
  rw [indexParentEval h]
  simp only [pow_one,indexParentDegree,Mode.slope,split,minus,he,ite_true,decide_true,
    Mode.positive,Nat.reduceMul,Nat.reduceDiv]
  rw [indexPoint_power (j:=3*(w/2)) _ _ _ (by omega)]
  simp only [Bool.not_true,Bool.false_and,signed,Bool.false_eq_true,ite_false]
  apply indexZPower_sub_unit h
  have hd := h.d_pos
  apply indexNoRankBetween d 1 _ (by omega) <;> omega

theorem indexExclude_twoPos (h : IndexRootParameters p e d) (w : ℤ) (s : Bool) (r : ℕ)
    (hr : allowed .twoPos r) (hR : (r:ℤ)=w-2*d) :
    IsUnit (indexEval p e d (w,s) (poly .twoPos r)) := by
  apply indexEval_unit_of_parent_power w s hr 1
  rw [indexParentEval h]
  simp only [pow_one,indexParentDegree,Mode.slope,split,minus,ite_true,
    Mode.positive,Nat.reduceMul,Nat.reduceDiv]
  rw [show (2:ℕ)=2*1 by decide,indexPoint_power_even]
  apply indexZPower_sub_unit h
  have hd := h.d_pos
  have h₂ : r%4=2 := hr.2
  apply indexNoRankBetween d 1 _ (by omega) <;> omega

end FibFrame.Gates
