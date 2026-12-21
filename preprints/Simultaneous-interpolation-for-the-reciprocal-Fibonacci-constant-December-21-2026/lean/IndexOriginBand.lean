module

public import IndexOriginPivot

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass FibonacciSpacing
namespace FibFrame.Gates
variable {p e d n : ℕ}

theorem indexOrigin_skip8 (h : IndexRootParameters p e d) (w : ℤ) (s : Bool) (r : ℕ)
    (hr : allowed .eightNeg r) (hR : (r:ℤ)=d-4*w) :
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
    apply indexNoRankBetween d 1 _ (by omega) <;> omega
  · apply indexEval_unit_of_parent_power w s hr 1
    rw [indexParentEval h]
    simp only [pow_one,indexParentDegree,Mode.slope,split,minus,he,ite_false,decide_false,
      Mode.positive,Bool.false_eq_true,Nat.reduceMul,Nat.reduceDiv,add_zero]
    rw [show (8:ℕ)=2*4 by decide,indexPoint_power_even]
    apply indexZPower_sub_unit h
    apply indexNoRankBetween d 0 _ (by omega) <;> omega


def originOneCell (w : ℤ) : Cell := (.oneNeg,(-w/2).toNat)

theorem indexOrigin_band (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (m : Mode) (r : ℕ)
    (hr : allowed m r) (hp : m.positive = false)
    (hl : -400 ≤ indexGateCenter m r w)
    (hu : indexGateCenter m r w ≤ 6*(d:ℤ)+400) :
    IsUnit (indexEval p e d (w,s) (poly m r)) ∨
      (m,r) = IndexFamily.firstEven.negCell d w ∨ (m,r) = originOneCell w := by
  by_cases hRank : (2*(d:ℤ)) ∣ indexGateNumerator m r w
  · obtain ⟨l,hlr⟩ := hRank
    have hc := indexGateCenter_eq m r d w l hlr
    have hl' : 0*(d:ℤ)-400 ≤ indexGateCenter m r w := by omega
    have hL := index_band_integer (show 400 < (d:ℤ) by exact_mod_cast hd) (hc ▸ hl') (hc ▸ hu)
    have hR := hr.1
    cases m <;> try contradiction
    case sixNeg =>
      have hll : l = 0 ∨ l = 1 := by norm_num [Mode.slope] at hL; omega
      rcases hll with rfl|rfl
      · left
        rw [← indexOrigin_shift_eval h]
        apply indexExclude_sixNeg_fifth h (by omega) _ _ r hr
        norm_num [indexGateNumerator,Mode.slope,Mode.positive] at hlr
        omega
      · exact Or.inl (indexExclude_sixNeg_first h w s r hr (by
          norm_num [indexGateNumerator,Mode.slope,Mode.positive] at hlr
          omega))
    case eightNeg =>
      have hll : l = 0 ∨ l = 1 ∨ l = 2 := by norm_num [Mode.slope] at hL; omega
      rcases hll with rfl|rfl|rfl
      · norm_num [indexGateNumerator,Mode.slope,Mode.positive] at hlr
        have h₂ : 4 ∣ r := by omega
        refine Or.inl (indexEval_unit_of_parent_power w s hr 1 ?_)
        rw [indexParentEval h]
        simp only [pow_one,indexParentDegree,Mode.slope,split,minus,h₂,ite_true,decide_true,
          Mode.positive,Bool.false_eq_true,ite_false,Nat.reduceMul,Nat.reduceDiv]
        rw [show (4:ℕ)=2*2 by decide,indexPoint_power_even]
        apply indexZPower_sub_unit h
        apply indexNoRankBetween d 0 _ (by omega) <;> omega
      · exact Or.inl (indexOrigin_skip8 h w s r hr (by
          norm_num [indexGateNumerator,Mode.slope,Mode.positive] at hlr
          omega))
      · right; left
        refine Prod.ext rfl ?_
        change r = (2*(d:ℤ)-4*w).toNat
        norm_num [indexGateNumerator,Mode.slope,Mode.positive] at hlr
        omega
    case oneNeg =>
      have hll : l = 0 := by norm_num [Mode.slope] at hL; omega
      subst l
      refine Or.inr (Or.inr (Prod.ext rfl ?_))
      change r = (-w/2).toNat
      norm_num [indexGateNumerator,Mode.slope,Mode.positive] at hlr
      omega
  · exact Or.inl (indexEval_unit_of_not_rank h _ hr hRank)

theorem indexOrigin_earlier (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hw : w%2=0) (hr : 12*w+24 ≤ 3*(d:ℤ))
    {i j : IndexCellNumber n} (hi : indexCells n i = IndexFamily.firstEven.negCell d w)
    (hj : j ∈ indexEarlier (indexCells n) i)
    (hl : -400 ≤ 12*w+indexSpan (indexCells n j)) :
    IsUnit (indexEval p e d (w,s) (indexGate (indexCells n j))) ∨
      indexCells n j = originOneCell w := by
  have hjs := (Finset.mem_filter.mp hj).2.1
  have hsign := (Finset.mem_filter.mp hj).2.2
  rw [hi] at hsign
  change (indexCells n j).1.positive = false at hsign
  have hv := indexSpan_earlier n hj
  rw [hi,indexSpan_negCell .firstEven d w (by change 12*w < 6*(d:ℤ);omega) hw] at hv
  change indexSpan (indexCells n j) ≤ 6*(d:ℤ)-12*w at hv
  have hC := indexGateCenter_eq_span (indexCells n j) w
  simp only [hsign,Bool.false_eq_true,ite_false] at hC
  rcases indexOrigin_band h hd w s _ _ (indexCells_allowed n j) hsign
      (by omega) (by omega) with hU|he|he
  · exact Or.inl hU
  · exact (hjs.ne (indexCells_inj n (he.trans hi.symm))).elim
  · exact Or.inr he

end FibFrame.Gates
