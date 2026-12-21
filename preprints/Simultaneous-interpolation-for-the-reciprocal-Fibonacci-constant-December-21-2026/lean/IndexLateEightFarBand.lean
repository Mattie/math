module

public import IndexLateEightGeometry
public import IndexOriginPrefix

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates

variable {p e d n : ℕ}

def indexLateEightEarlyCubic (d : ℕ) (w : ℤ) : Cell := (.sixNeg,(2*(d:ℤ)-3*w).toNat)
def indexLateEightPossibleCubic (d : ℕ) (w : ℤ) (s : Bool) : Cell :=
  if s then indexLateEightCubic d w else indexLateEightEarlyCubic d w

private theorem indexLateEight_odd_cubic (h : IndexRootParameters p e d) (w l : ℤ)
    (s : Bool) (r : ℕ) (hr : allowed .sixNeg r) (hR : (r:ℤ)=l*d-3*w)
    (hl : l=1 ∨ l=3) : IsUnit (indexEval p e d (w,s) (poly .sixNeg r)) := by
  have hd := h.d_pos
  have he := hr.2
  apply indexEval_unit_of_parent_power w s hr 2
  rw [indexParentEval h]
  simp only [indexParentDegree,Mode.slope,split,minus,ite_false,Mode.positive,
    Bool.false_eq_true,Nat.reduceMul,Nat.reduceDiv,add_zero]
  rw [← pow_mul,show (3*2:ℕ)=2*3 by decide,indexPoint_power_even,indexZPower_pow]
  apply indexZPower_sub_unit h
  rcases hl with rfl|rfl
  · apply indexNoRankBetween d 0 _ (by omega) <;> omega
  · apply indexNoRankBetween d 1 _ (by omega) <;> omega

private theorem indexLateEight_late_negative_cubic (h : IndexRootParameters p e d)
    (w : ℤ) (hw : w%2=0) (r : ℕ) (hr : allowed .sixNeg r) (hR : (r:ℤ)=4*d-3*w) :
    IsUnit (indexEval p e d (w,false) (poly .sixNeg r)) := by
  have hd := h.d_pos
  have he := hr.2
  apply indexEval_unit_of_parent_power w false hr 1
  rw [indexParentEval h]
  simp only [pow_one,indexParentDegree,Mode.slope,split,minus,ite_false,Mode.positive,
    Bool.false_eq_true,Nat.reduceMul,Nat.reduceDiv,add_zero]
  rw [indexPoint_power (j:=3*(w/2)) _ _ _ (by omega)]
  have h₃ : decide (Odd (3:ℕ)) = true := by decide
  simp only [Bool.not_false,h₃,Bool.true_and]
  rw [indexZPower_signed h,ite_eq_left (show true=true from rfl)]
  apply indexZPower_sub_unit h
  apply indexNoRankBetween d 0 _ (by omega) <;> omega

theorem indexLateEight_far_band (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hw : w%2=0) (m : Mode) (r : ℕ) (hr : allowed m r) (hs : m.positive=false)
    (hl : 4*(d:ℤ)-400 ≤ indexGateCenter m r w) (hu : indexGateCenter m r w ≤ 18*(d:ℤ)) :
    IsUnit (indexEval p e d (w,s) (poly m r)) ∨ (m,r)=indexLateEightPossibleCubic d w s ∨
      (m,r)=IndexFamily.firstEven.negCell d w ∨ (m,r)=indexPlusNegCell d w := by
  by_cases hRank : (2*(d:ℤ)) ∣ indexGateNumerator m r w
  · obtain ⟨l,hlr⟩ := hRank
    have hc := indexGateCenter_eq m r d w l hlr
    have hL := index_band_integer (show 400 < (d:ℤ) by exact_mod_cast hd) (hc ▸ hl)
      (show _ ≤ 18*(d:ℤ)+400 from by omega)
    cases m <;> try contradiction
    case sixNeg =>
      norm_num [indexGateNumerator,Mode.slope,Mode.positive] at hlr hL
      have hr' : (r:ℤ)=l*d-3*w := by
        apply mul_left_cancel₀ (a:=(2:ℤ)) (by decide)
        linear_combination hlr
      rcases (show l=2 ∨ l=4 ∨ (l=1 ∨ l=3) by omega) with rfl|rfl|ho
      · cases s
        · right; left
          refine Prod.ext rfl ?_
          change r=(2*(d:ℤ)-3*w).toNat
          omega
        · exact Or.inl (indexTail_six_unit h w 2 r hr hr' (Or.inl rfl) hw)
      · cases s
        · exact Or.inl (indexLateEight_late_negative_cubic h w hw r hr hr')
        · right; left
          refine Prod.ext rfl ?_
          change r=(4*(d:ℤ)-3*w).toNat
          omega
      · exact Or.inl (indexLateEight_odd_cubic h w l s r hr hr' ho)
    case eightNeg =>
      norm_num [indexGateNumerator,Mode.slope,Mode.positive] at hlr hL
      rcases (show l=2 ∨ l=6 ∨ (l=3 ∨ l=4 ∨ l=5) by omega) with rfl|rfl|ho
      · right; right; left
        refine Prod.ext rfl ?_
        change r=(2*(d:ℤ)-4*w).toNat
        omega
      · right; right; right
        refine Prod.ext rfl ?_
        change r=(6*(d:ℤ)-4*w).toNat
        omega
      · exact Or.inl (indexTail_eight_unit h w l s r hr
          (by apply mul_left_cancel₀ (a:=(2:ℤ)) (by decide); linear_combination hlr) ho)
    case oneNeg => norm_num [Mode.slope] at hL; omega
  · exact Or.inl (indexEval_unit_of_not_rank h _ hr hRank)

theorem indexLateEight_far_earlier (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hw : w%2=0) (hR : 12*w+24≤3*(d:ℤ))
    {i j : IndexCellNumber n} (hi : indexCells n i=indexPlusNegCell d w)
    (hj : j ∈ indexEarlierHigh (indexCells n) i (indexOriginSplit d w)) :
    IsUnit (indexEval p e d (w,s) (indexGate (indexCells n j))) ∨
      indexCells n j=indexLateEightPossibleCubic d w s ∨ indexCells n j=IndexFamily.firstEven.negCell d w := by
  obtain ⟨hJ,hH⟩ := Finset.mem_filter.mp hj
  obtain ⟨_,hji,hs⟩ := Finset.mem_filter.mp hJ
  have hS : (indexPlusNegCell d w).1.positive=false := rfl
  rw [hi,hS] at hs
  have hTrim := indexTrim_bounds (4*(d:ℤ)-12*w) (by omega)
  change 48*(indexOriginSplit d w:ℤ) ≤ _ ∧ _ < 48*((indexOriginSplit d w:ℤ)+6) at hTrim
  have hv := indexSpan_earlier n hJ
  rw [hi,indexPlusNegCell_span d w (by omega)] at hv
  have hc := indexGateCenter_eq_span (indexCells n j) w
  simp only [hs,Bool.false_eq_true,ite_false] at hc
  have hspan := (indexSpan_height (indexCells n j)).1
  rcases indexLateEight_far_band h hd w s hw _ _ (indexCells_allowed n j) hs (by omega) (by omega) with
    hu|hC|hE|he
  · exact Or.inl hu
  · exact Or.inr (Or.inl hC)
  · exact Or.inr (Or.inr hE)
  · exact (hji.ne (indexCells_inj n (he.trans hi.symm))).elim

end FibFrame.Gates
