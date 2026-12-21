module

public import IndexTailPair
public import IndexHalfBand

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates

variable {p e d n : ℕ}

theorem indexTail_eight_unit (h : IndexRootParameters p e d) (w l : ℤ) (s : Bool) (r : ℕ)
    (hr : allowed .eightNeg r) (hR : (r:ℤ)=l*d-4*w) (hl : l=3 ∨ l=4 ∨ l=5) :
    IsUnit (indexEval p e d (w,s) (poly .eightNeg r)) := by
  have hd := h.d_pos
  have h₂ := hr.2
  rcases (show l=4 ∨ (l=3 ∨ l=5) by omega) with rfl|hh
  · have he : 4 ∣ r := by omega
    apply indexEval_unit_of_parent_power w s hr 1
    rw [indexParentEval h]
    simp only [pow_one,indexParentDegree,Mode.slope,split,minus,he,ite_true,decide_true,
      Mode.positive,Bool.false_eq_true,ite_false,Nat.reduceMul,Nat.reduceDiv]
    rw [show (4:ℕ)=2*2 by decide,indexPoint_power_even]
    apply indexZPower_sub_unit h
    apply indexNoRankBetween d 1 _ (by omega) <;> omega
  · by_cases he : 4 ∣ r
    · apply indexEval_unit_of_parent_power w s hr 2
      rw [indexParentEval h]
      simp only [indexParentDegree,Mode.slope,split,minus,he,ite_true,decide_true,
        Mode.positive,Bool.false_eq_true,ite_false,Nat.reduceMul,Nat.reduceDiv]
      rw [← pow_mul,show (4*2:ℕ)=2*4 by decide,indexPoint_power_even,indexZPower_pow]
      apply indexZPower_sub_unit h
      rcases hh with rfl|rfl
      · apply indexNoRankBetween d 2 _ (by omega) <;> omega
      · apply indexNoRankBetween d 3 _ (by omega) <;> omega
    · apply indexEval_unit_of_parent_power w s hr 1
      rw [indexParentEval h]
      simp only [pow_one,indexParentDegree,Mode.slope,split,minus,he,ite_false,decide_false,
        Mode.positive,Bool.false_eq_true,ite_false,Nat.reduceMul,Nat.reduceDiv,add_zero]
      rw [show (8:ℕ)=2*4 by decide,indexPoint_power_even]
      apply indexZPower_sub_unit h
      rcases hh with rfl|rfl
      · apply indexNoRankBetween d 1 _ (by omega) <;> omega
      · apply indexNoRankBetween d 2 _ (by omega) <;> omega

theorem indexTail_six_unit (h : IndexRootParameters p e d) (w l : ℤ) (r : ℕ)
    (hr : allowed .sixNeg r) (hR : (r:ℤ)=l*d-3*w) (hl : l=2 ∨ l=3) (hw : w%2=0) :
    IsUnit (indexEval p e d (w,true) (poly .sixNeg r)) := by
  have hd := h.d_pos
  have he := hr.2
  rcases hl with rfl|rfl
  · apply indexEval_unit_of_parent_power w true hr 1
    rw [indexParentEval h]
    simp only [pow_one,indexParentDegree,Mode.slope,split,minus,ite_false,Mode.positive,
      Bool.false_eq_true,Nat.reduceMul,Nat.reduceDiv,add_zero]
    rw [indexPoint_power (j:=3*(w/2)) _ _ _ (by omega)]
    simp only [Bool.not_true,Bool.false_and,signed,Bool.false_eq_true,ite_false]
    apply indexZPower_sub_unit h
    apply indexNoRankBetween d 0 _ (by omega) <;> omega
  · apply indexEval_unit_of_parent_power w true hr 2
    rw [indexParentEval h]
    simp only [indexParentDegree,Mode.slope,split,minus,ite_false,Mode.positive,
      Bool.false_eq_true,Nat.reduceMul,Nat.reduceDiv,add_zero]
    rw [← pow_mul,show (3*2:ℕ)=2*3 by decide,indexPoint_power_even,indexZPower_pow]
    apply indexZPower_sub_unit h
    apply indexNoRankBetween d 1 _ (by omega) <;> omega

theorem indexTail_sixOther_root (h : IndexRootParameters p e d) (w : ℤ) (s : Bool) (r : ℕ)
    (hR : (r:ℤ)=3*w-2*d) (hr : 0 < r) (hw : w%2=0) (hs : 4 ∣ r → s=true) :
    indexEval p e d (w,s) (poly .sixOther r) = 0 := by
  have h₂ : 2 ∣ r := by omega
  have hd := h.d_pos
  by_cases he : 4 ∣ r
  · have hs' := hs he
    subst s
    apply indexRoot_of_parent (hr := ⟨hr,h₂⟩)
    · rw [indexParentEval h]
      simp only [indexParentDegree,Mode.slope,split,minus,he,ite_true,decide_true,
        Mode.positive,Nat.reduceMul,Nat.reduceDiv]
      rw [indexPoint_power (j:=3*(w/2)) _ _ _ (by omega)]
      simp only [Bool.not_true,Bool.false_and,signed,Bool.false_eq_true,ite_false]
      exact indexZPower_eq h _ _ ⟨1,by omega⟩
    · intro hc
      rw [indexGateCoeffEval h]
      have hc₀ : r % 3 = 0 := by simpa [cut,Mode.slope] using hc
      simp only [step,divisor,Mode.slope,split,minus,he,hc,ite_true,decide_true,
        Mode.positive,Nat.reduceMul,Nat.reduceDiv]
      rw [indexPoint_power (j:=w/2) _ _ _ (by omega)]
      simp only [Bool.not_true,Bool.false_and,signed,Bool.false_eq_true,ite_false]
      apply indexZPower_sub_unit h
      apply indexNoRankBetween d 0 _ (by omega) <;> omega
  · apply indexRoot_of_parent (hr := ⟨hr,h₂⟩)
    · rw [indexParentEval h]
      simp only [indexParentDegree,Mode.slope,split,minus,he,ite_false,decide_false,
        Mode.positive,ite_true,Bool.false_eq_true,add_zero,Nat.reduceMul,Nat.reduceDiv]
      rw [show (6:ℕ)=2*3 by decide,indexPoint_power_even]
      exact indexZPower_eq h _ _ ⟨1,by omega⟩
    · intro hc
      rw [indexGateCoeffEval h]
      have hc₀ : r % 3 = 0 := by simpa [cut,Mode.slope] using hc
      simp only [step,divisor,Mode.slope,split,minus,he,hc,ite_false,ite_true,decide_false,
        Mode.positive,Bool.false_eq_true,add_zero,Nat.reduceMul,Nat.reduceDiv]
      rw [show (2:ℕ)=2*1 by decide,indexPoint_power_even]
      apply indexZPower_sub_unit h
      apply indexNoRankBetween d 0 _ (by omega) <;> omega

theorem indexTail_six_band (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (hw : w%4=0) (m : Mode) (r : ℕ) (hr : allowed m r) (hp : m.positive = false)
    (hl : 8*(d:ℤ)-400 ≤ indexGateCenter m r w) (hu : indexGateCenter m r w ≤ 16*(d:ℤ)) :
    IsUnit (indexEval p e d (w,true) (poly m r)) ∨ (m,r) = IndexFamily.fourth.negCell d w := by
  by_cases hRank : (2*(d:ℤ)) ∣ indexGateNumerator m r w
  · obtain ⟨l,hlr⟩ := hRank
    have hc := indexGateCenter_eq m r d w l hlr
    have hL := index_band_integer (show 400 < (d:ℤ) by exact_mod_cast hd) (hc ▸ hl)
      (show _ ≤ 16*(d:ℤ)+400 from by omega)
    cases m <;> try contradiction
    case sixNeg =>
      norm_num [indexGateNumerator,Mode.slope,Mode.positive] at hlr hL
      by_cases he : l=4
      · subst l
        right
        refine Prod.ext (show Mode.sixNeg = (IndexFamily.fourth.negCell d w).1 from rfl) ?_
        change r = (4*(d:ℤ)-3*w).toNat
        omega
      · exact Or.inl (indexTail_six_unit h w l r hr
          (by apply mul_left_cancel₀ (a:=(2:ℤ)) (by decide); linear_combination hlr) (by omega) (by omega))
    case eightNeg =>
      norm_num [indexGateNumerator,Mode.slope,Mode.positive] at hlr hL
      exact Or.inl (indexTail_eight_unit h w l true r hr
        (by apply mul_left_cancel₀ (a:=(2:ℤ)) (by decide); linear_combination hlr) (by omega))
    case oneNeg => norm_num [Mode.slope] at hL; omega
  · exact Or.inl (indexEval_unit_of_not_rank h _ hr hRank)

theorem indexTail_six_earlier (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (hw : w%4=0) (hR : 12*w < 16*(d:ℤ))
    {i j : IndexCellNumber n} (hi : indexCells n i = IndexFamily.fourth.negCell d w)
    (hj : j ∈ indexEarlier (indexCells n) i)
    (hLo : 8*(d:ℤ)-400 ≤ indexGateCenter (indexCells n j).1 (indexCells n j).2 w) :
    IsUnit (indexEval p e d (w,true) (indexGate (indexCells n j))) := by
  have hjs := (Finset.mem_filter.mp hj).2.1
  have hsign := (Finset.mem_filter.mp hj).2.2
  rw [hi,IndexFamily.negCell_sign] at hsign
  have hF : IndexFamily.fourth.parity w := hw
  have hv := indexSpan_earlier n hj
  rw [hi,indexSpan_negCell IndexFamily.fourth d w hR hF] at hv
  have hC := indexGateCenter_eq_span (indexCells n j) w
  simp only [hsign,Bool.false_eq_true,ite_false] at hC
  rcases indexTail_six_band h hd w hw _ _ (indexCells_allowed n j) hsign hLo (by dsimp [IndexFamily.right] at hv; omega) with hU|he
  · exact hU
  · exact (hjs.ne (indexCells_inj n (he.trans hi.symm))).elim

end FibFrame.Gates
