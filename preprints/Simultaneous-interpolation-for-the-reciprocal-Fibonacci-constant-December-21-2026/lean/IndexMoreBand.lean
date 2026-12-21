module

public import IndexMoreGeometry

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates

variable {p e d n : ℕ}

private theorem indexMore_six_unit (h : IndexRootParameters p e d) (w l : ℤ) (s : Bool)
    (r : ℕ) (hr : allowed .sixNeg r) (hR : (r:ℤ)=l*d-3*w)
    (hl : l = -3 ∨ l = -1 ∨ l = 1 ∨ l = 3) :
    IsUnit (indexEval p e d (w,s) (poly .sixNeg r)) := by
  apply indexEval_unit_of_parent_power w s hr 2
  rw [indexParentEval h]
  simp only [indexParentDegree,Mode.slope,split,minus,ite_false,Mode.positive,Bool.false_eq_true,
    Nat.reduceMul,Nat.reduceDiv,add_zero]
  rw [← pow_mul,show (3*2:ℕ)=2*3 by decide,indexPoint_power_even,indexZPower_pow]
  apply indexZPower_sub_unit h
  have h₄ := hr.2
  have hd := h.d_pos
  rcases hl with rfl|rfl|rfl|rfl
  · apply indexNoRankBetween d (-2) _ (by omega) <;> omega
  · apply indexNoRankBetween d (-1) _ (by omega) <;> omega
  · apply indexNoRankBetween d 0 _ (by omega) <;> omega
  · apply indexNoRankBetween d 1 _ (by omega) <;> omega

private theorem indexMore_eight_unit (h : IndexRootParameters p e d) (w l : ℤ) (s : Bool)
    (r : ℕ) (hr : allowed .eightNeg r) (hR : (r:ℤ)=l*d-4*w)
    (hl : l = -5 ∨ l = -4 ∨ l = -3 ∨ l = -1 ∨ l = 0 ∨ l = 1 ∨ l = 3 ∨ l = 4 ∨ l = 5) :
    IsUnit (indexEval p e d (w,s) (poly .eightNeg r)) := by
  have hd := h.d_pos
  have h₂ := hr.2
  rcases (show l=0 ∨ l=4 ∨ l = -4 ∨ (l = -5 ∨ l = -3 ∨ l = -1 ∨ l = 1 ∨ l = 3 ∨ l = 5) by omega) with rfl|rfl|rfl|hh
  · have he : 4 ∣ r := by omega
    apply indexEval_unit_of_parent_power w s hr 1
    rw [indexParentEval h]
    simp only [pow_one,indexParentDegree,Mode.slope,split,minus,he,ite_true,decide_true,
      Mode.positive,Bool.false_eq_true,ite_false,Nat.reduceMul,Nat.reduceDiv]
    rw [show (4:ℕ)=2*2 by decide,indexPoint_power_even]
    apply indexZPower_sub_unit h
    apply indexNoRankBetween d 0 _ (by omega) <;> omega
  · have he : 4 ∣ r := by omega
    apply indexEval_unit_of_parent_power w s hr 1
    rw [indexParentEval h]
    simp only [pow_one,indexParentDegree,Mode.slope,split,minus,he,ite_true,decide_true,
      Mode.positive,Bool.false_eq_true,ite_false,Nat.reduceMul,Nat.reduceDiv]
    rw [show (4:ℕ)=2*2 by decide,indexPoint_power_even]
    apply indexZPower_sub_unit h
    apply indexNoRankBetween d 1 _ (by omega) <;> omega
  · have he : 4 ∣ r := by omega
    apply indexEval_unit_of_parent_power w s hr 1
    rw [indexParentEval h]
    simp only [pow_one,indexParentDegree,Mode.slope,split,minus,he,ite_true,decide_true,
      Mode.positive,Bool.false_eq_true,ite_false,Nat.reduceMul,Nat.reduceDiv]
    rw [show (4:ℕ)=2*2 by decide,indexPoint_power_even]
    apply indexZPower_sub_unit h
    apply indexNoRankBetween d (-1) _ (by omega) <;> omega
  · by_cases he : 4 ∣ r
    · apply indexEval_unit_of_parent_power w s hr 2
      rw [indexParentEval h]
      simp only [indexParentDegree,Mode.slope,split,minus,he,ite_true,decide_true,
        Mode.positive,Bool.false_eq_true,ite_false,Nat.reduceMul,Nat.reduceDiv]
      rw [← pow_mul,show (4*2:ℕ)=2*4 by decide,indexPoint_power_even,indexZPower_pow]
      apply indexZPower_sub_unit h
      rcases hh with rfl|rfl|rfl|rfl|rfl|rfl
      · apply indexNoRankBetween d (-2) _ (by omega) <;> omega
      · apply indexNoRankBetween d (-1) _ (by omega) <;> omega
      · apply indexNoRankBetween d 0 _ (by omega) <;> omega
      · apply indexNoRankBetween d 1 _ (by omega) <;> omega
      · apply indexNoRankBetween d 2 _ (by omega) <;> omega
      · apply indexNoRankBetween d 3 _ (by omega) <;> omega
    · apply indexEval_unit_of_parent_power w s hr 1
      rw [indexParentEval h]
      simp only [pow_one,indexParentDegree,Mode.slope,split,minus,he,ite_false,decide_false,
        Mode.positive,Bool.false_eq_true,Nat.reduceMul,Nat.reduceDiv,add_zero]
      rw [show (8:ℕ)=2*4 by decide,indexPoint_power_even]
      apply indexZPower_sub_unit h
      rcases hh with rfl|rfl|rfl|rfl|rfl|rfl
      · apply indexNoRankBetween d (-3) _ (by omega) <;> omega
      · apply indexNoRankBetween d (-2) _ (by omega) <;> omega
      · apply indexNoRankBetween d (-1) _ (by omega) <;> omega
      · apply indexNoRankBetween d 0 _ (by omega) <;> omega
      · apply indexNoRankBetween d 1 _ (by omega) <;> omega
      · apply indexNoRankBetween d 2 _ (by omega) <;> omega

theorem indexMore_band (rev : Bool) (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hw : w%2=1) (m : Mode) (r : ℕ)
    (hr : allowed m r) (hp : m.positive = false)
    (hl : indexMoreStart rev*d-400 ≤ indexGateCenter m r w)
    (hu : indexGateCenter m r w ≤ (indexHalfFamily rev).right*d) :
    IsUnit (indexEval p e d (w,s) (poly m r)) ∨ (m,r) = (indexHalfFamily rev).negCell d w ∨
      (m,r) = indexMoreEarlierCell rev d w := by
  by_cases hRank : (2*(d:ℤ)) ∣ indexGateNumerator m r w
  · obtain ⟨l,hlr⟩ := hRank
    have hc := indexGateCenter_eq m r d w l hlr
    have hL := index_band_integer (show 400 < (d:ℤ) by exact_mod_cast hd) (hc ▸ hl)
      (show _ ≤ (indexHalfFamily rev).right*d+400 from by omega)
    cases m <;> try contradiction
    case sixNeg =>
      have h₄ := hr.2
      norm_num [indexGateNumerator,Mode.slope,Mode.positive] at hlr
      have hh : l = -3 ∨ l = -1 ∨ l = 1 ∨ l = 3 := by
        cases rev <;> norm_num [indexMoreStart,indexHalfFamily,IndexFamily.right,Mode.slope] at hL <;>
          have hContra : l ≠ -4 ∧ l ≠ -2 ∧ l ≠ 0 ∧ l ≠ 2 ∧ l ≠ 4 := by
            refine ⟨?_,?_,?_,?_,?_⟩ <;> intro he <;> subst l <;> omega
        all_goals omega
      exact Or.inl (indexMore_six_unit h w l s r hr (by apply mul_left_cancel₀ (a:=(2:ℤ)) (by decide); linear_combination hlr) hh)
    case eightNeg =>
      norm_num [indexGateNumerator,Mode.slope,Mode.positive] at hlr
      have hh : l = -5 ∨ l = -4 ∨ l = -3 ∨ l = -1 ∨ l = 0 ∨ l = 1 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨
          l = (if rev then (2:ℤ) else 6) ∨ l = indexMoreIntermediate rev := by
        cases rev <;> norm_num [indexMoreStart,indexHalfFamily,IndexFamily.right,Mode.slope,indexMoreIntermediate] at hL ⊢ <;> omega
      by_cases he : l = (if rev then (2:ℤ) else 6)
      · right
        left
        refine Prod.ext (by cases rev <;> rfl) ?_
        cases rev <;> norm_num [indexHalfFamily,IndexFamily.negCell,IndexFamily.negRem] at he ⊢ <;>
          subst l <;> omega
      · by_cases he' : l = indexMoreIntermediate rev
        · right
          right
          refine Prod.ext rfl ?_
          change r = (indexMoreIntermediate rev*d-4*w).toNat
          subst l
          have hEq : (r:ℤ)=indexMoreIntermediate rev*d-4*w := by
            apply mul_left_cancel₀ (a:=(2:ℤ)) (by decide)
            linear_combination hlr
          omega
        · exact Or.inl (indexMore_eight_unit h w l s r hr
            (by apply mul_left_cancel₀ (a:=(2:ℤ)) (by decide); linear_combination hlr) (by omega))
    case oneNeg =>
      norm_num [indexGateNumerator,Mode.slope,Mode.positive] at hlr
      have he : w = 2*((d:ℤ)*l-r) := by linear_combination hlr
      omega
  · exact Or.inl (indexEval_unit_of_not_rank h _ hr hRank)

theorem indexMore_earlier (rev : Bool) (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hw : w%2=1) (hR : 12*w < (indexHalfFamily rev).right*d)
    {i j : IndexCellNumber n} (hi : indexCells n i = (indexHalfFamily rev).negCell d w)
    (hj : j ∈ indexEarlier (indexCells n) i)
    (hLo : indexMoreStart rev*d-400 ≤ indexGateCenter (indexCells n j).1 (indexCells n j).2 w) :
    IsUnit (indexEval p e d (w,s) (indexGate (indexCells n j))) ∨
      indexCells n j = indexMoreEarlierCell rev d w := by
  have hjs := (Finset.mem_filter.mp hj).2.1
  have hsign := (Finset.mem_filter.mp hj).2.2
  rw [hi,IndexFamily.negCell_sign] at hsign
  have hF : (indexHalfFamily rev).parity w := by cases rev <;> exact hw
  have hv := indexSpan_earlier n hj
  rw [hi,indexSpan_negCell (indexHalfFamily rev) d w hR hF] at hv
  have hC := indexGateCenter_eq_span (indexCells n j) w
  simp only [hsign,Bool.false_eq_true,ite_false] at hC
  rcases indexMore_band rev h hd w s hw _ _ (indexCells_allowed n j) hsign hLo (by omega) with hU|he|hE
  · exact Or.inl hU
  · exact (hjs.ne (indexCells_inj n (he.trans hi.symm))).elim
  · exact Or.inr hE

end FibFrame.Gates
