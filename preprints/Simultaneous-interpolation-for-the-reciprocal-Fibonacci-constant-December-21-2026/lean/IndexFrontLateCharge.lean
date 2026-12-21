module

public import IndexFrontEvenCharge

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass FibonacciSpacing
namespace FibFrame.Gates

variable {p e d n : ℕ}

def indexFrontLateWindowLo (n d : ℕ) : ℝ :=
  (15:ℝ)*d/12+2*(Mode.eightPos.cutoff:ℝ)*n+2

theorem indexFrontLateLo_gt (n d : ℕ) : (d:ℝ) < indexFrontLateWindowLo n d := by
  have hA : 0 ≤ (Mode.eightPos.cutoff:ℝ)*n :=
    mul_nonneg (cutoff_range _).1.le (Nat.cast_nonneg n)
  unfold indexFrontLateWindowLo
  linarith only [hA,Nat.cast_nonneg (α:=ℝ) d]

theorem indexFrontLateLo_le (n d : ℕ) :
    indexFrontLateWindowLo n d ≤ indexFrontEvenWindowLo n d := by
  have hh : (Mode.eightPos.cutoff:ℝ) ≤ (Mode.sixOther.cutoff:ℝ) := by
    norm_num [Mode.cutoff,Numeric.a,Numeric.i]
  have hN := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) n)
  unfold indexFrontLateWindowLo indexFrontEvenWindowLo
  linarith only [hN,Nat.cast_nonneg (α:=ℝ) d]

private theorem indexFrontLate_room (n d : ℕ) (w : ℤ)
    (hLo : indexFrontLateWindowLo n d ≤ (w:ℝ)) (hCell : indexFrontTwoCell d w ∈ cells n) :
    16*(d:ℤ)+24 ≤ 12*w := by
  have hw : (d:ℤ)<w := by exact_mod_cast (indexFrontLateLo_gt n d).trans_le hLo
  have hr := Int.toNat_of_nonneg (indexFrontTwo_rem_pos d w hw).le
  have he : ((indexFrontTwoCell d w).2:ℝ) = (w:ℝ)-(d:ℝ) := by
    change (((indexFrontTwoRem d w).toNat:ℕ):ℝ) = _
    unfold indexFrontTwoRem at hr
    exact_mod_cast hr
  have hCap := (mem_cells_real.mp hCell).2
  change ((indexFrontTwoCell d w).2:ℝ) ≤ 2*(Mode.twoPos.cutoff:ℝ)*n at hCap
  have hz : (Mode.twoPos.cutoff:ℝ) ≤ 4*(Mode.eightPos.cutoff:ℝ) := by
    norm_num [Mode.cutoff,Numeric.z,Numeric.a]
  have hN := mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg (α:=ℝ) n)
  have hh : 16*(d:ℝ)+24 ≤ 12*(w:ℝ) := by unfold indexFrontLateWindowLo at hLo; linarith only [hLo,he,hCap,hN]
  exact_mod_cast hh

private theorem indexFrontLate_sixOther_middle (h : IndexRootParameters p e d)
    (w : ℤ) (s : Bool) (hw : (w-d)%4=2) (r : ℕ)
    (hr : allowed .sixOther r) (hR : (r:ℤ)=3*w-3*d) :
    IsUnit (indexEval p e d (w,s) (poly .sixOther r)) := by
  have he : ¬ 4 ∣ r := by omega
  have h₂ := hr.2
  apply indexEval_unit_of_parent_power w s hr 1
  rw [indexParentEval h]
  simp only [pow_one,indexParentDegree,Mode.slope,split,minus,he,ite_false,decide_false,
    Mode.positive,ite_true,Bool.false_eq_true,Nat.reduceMul,Nat.reduceDiv,add_zero]
  rw [show (6:ℕ)=2*3 by decide,indexPoint_power_even]
  apply indexZPower_sub_unit h
  have hp : 0 < (d:ℤ) := by exact_mod_cast h.d_pos
  apply indexNoRankBetween d 1 _ hp <;> omega

theorem indexFrontLate_band (h : IndexRootParameters p e d) (hd : 400 < d) (hModFour : d%4=2)
    (w : ℤ) (hPhase : (w-d)%4=2) (hW : indexFrontLateWindowLo n d ≤ (w:ℝ))
    (m : Mode) (r : ℕ) (hr : (m,r) ∈ cells n) (hpos : m.positive = true)
    (hL : 12*(d:ℤ) ≤ indexGateCenter m r w) (hU : indexGateCenter m r w ≤ 16*(d:ℤ)+400) :
    IsUnit (indexEval p e d (w,true) (poly m r)) ∨ (m,r) = indexFrontTwoCell d w := by
  by_cases hRank : (2*(d:ℤ)) ∣ indexGateNumerator m r w
  · obtain ⟨l,hlr⟩ := hRank
    have hc := indexGateCenter_eq m r d w l hlr
    have hB := index_band_integer (show 400 < (d:ℤ) by exact_mod_cast hd)
      (show 12*(d:ℤ)-400 ≤ (((24/m.slope:ℕ):ℤ)*l)*d from by omega) (hc ▸ hU)
    cases m <;> try contradiction
    case twoPos =>
      right
      refine Prod.ext rfl ?_
      change r = (indexFrontTwoRem d w).toNat
      change 12 ≤ 12*l ∧ 12*l ≤ 16 at hB
      have he : l=1 := by omega
      subst l
      norm_num [indexGateNumerator,Mode.positive,Mode.slope,indexFrontTwoRem] at hlr ⊢
      omega
    case onePos =>
      change 12 ≤ 24*l ∧ 24*l ≤ 16 at hB
      omega
    case eightPos =>
      exfalso
      change 12 ≤ 3*l ∧ 3*l ≤ 16 at hB
      have hl : 3*l ≤ 15 := by omega
      have hc' : 12*w-3*r=(3*l)*d := by exact hc
      have ht := mul_le_mul_of_nonneg_right hl (show 0 ≤ (d:ℤ) by omega)
      have hBound : 12*(w:ℝ)-3*(r:ℝ) ≤ 15*(d:ℝ) := by
        have hh : 12*w-3*r ≤ 15*(d:ℤ) := hc'.symm ▸ ht
        exact_mod_cast hh
      have hCap := (mem_cells_real.mp hr).2
      change (r:ℝ) ≤ 8*(Mode.eightPos.cutoff:ℝ)*n at hCap
      unfold indexFrontLateWindowLo at hW
      linarith only [hBound,hCap,hW]
    case sixOther =>
      left
      change 12 ≤ 4*l ∧ 4*l ≤ 16 at hB
      have hl : l=3 ∨ l=4 := by omega
      norm_num [indexGateNumerator,Mode.positive,Mode.slope] at hlr
      rcases hl with rfl|rfl
      · exact indexFrontLate_sixOther_middle h w true hPhase r (mem_cells_real.mp hr).1 (by omega)
      · exact indexExclude_sixOther_fourth h w r (mem_cells_real.mp hr).1 (by omega) (by omega)
    case sixPos =>
      left
      change 12 ≤ 4*l ∧ 4*l ≤ 16 at hB
      have hl : l=3 ∨ l=4 := by omega
      norm_num [indexGateNumerator,Mode.positive,Mode.slope] at hlr
      rcases hl with rfl|rfl
      · exact indexFrontEven_six_middle h hd w true hPhase r (by omega)
      · exact indexExclude_sixPos h w 4 true r (mem_cells_real.mp hr).1.1 (by omega) (Or.inl rfl) (by omega)
  · exact Or.inl (indexEval_unit_of_not_rank h _ (mem_cells_real.mp hr).1 hRank)

set_option maxHeartbeats 700000 in
theorem indexFront_two_late_charge (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (hModFour : d%4=2) (hp : (w-d)%4=2) (hLo : indexFrontLateWindowLo n d ≤ (w:ℝ))
    (i : IndexCellNumber n) (hi : indexCells n i = indexFrontTwoCell d w) :
    IndexCharged (indexCells n) i p e d (w,true) := by
  let k := indexTrim (12*w-16*d)
  let H := height (indexCells n i).1 (indexCells n i).2
  have hC : indexFrontTwoCell d w ∈ cells n := hi ▸ (indexOrder n i).property
  have hRoom := indexFrontLate_room n d w hLo hC
  have hw : (d:ℤ)<w := by omega
  obtain ⟨hk,hTail⟩ := indexFrontTwo_tail h hd w true hRoom
  have hk' : k ≤ H := by simpa [H,hi] using hk
  have hRoot := indexFrontTwo_root h w true hw hp
  refine indexGate_charge_short (indexCells_inj n) (indexCells_allowed n) i (w,true)
    k (H-k) (Nat.add_sub_of_le hk') (hi.symm ▸ hRoot) ?_ ?_
  · have hsign : (indexCells n i).1.positive = true := by rw [hi]; rfl
    rw [hsign]
    change (indexTail true k (height (indexCells n i).1 (indexCells n i).2-k)).map _ = _
    rw [hi]
    exact hTail
  · intro j hj
    obtain ⟨hJ,hH⟩ := Finset.mem_filter.mp hj
    have hjs := (Finset.mem_filter.mp hJ).2.1
    have hsign : (indexCells n j).1.positive = true := by
      have ht := (Finset.mem_filter.mp hJ).2.2
      rw [hi] at ht
      exact ht
    have hv := indexSpan_earlier n hJ
    rw [hi,indexFrontTwo_span d w hw] at hv
    have hC' := indexGateCenter_eq_span (indexCells n j) w
    simp only [hsign,ite_true] at hC'
    have hT : 12*w-16*d < 48*((k:ℤ)+6) := (indexTrim_bounds _ (by omega)).2
    have hS := (indexSpan_height (indexCells n j)).1
    have hMem : indexCells n j ∈ cells n := (indexOrder n j).property
    rcases indexFrontLate_band h hd hModFour w hp hLo (indexCells n j).1 (indexCells n j).2
        hMem hsign (by omega) (by omega) with hU|he
    · exact hU
    · exact (hjs.ne (indexCells_inj n (he.trans hi.symm))).elim

end FibFrame.Gates
