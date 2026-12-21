module

public import IndexDeepCost
public import IndexDeepTails

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates

variable {p e d n : ℕ}

def indexDeepEight (l : ℕ) (d : ℕ) (w : ℤ) : Cell := (.eightNeg, (l*(d:ℤ)-4*w).toNat)
def indexDeepCubicPrior (d : ℕ) (w : ℤ) (s : Bool) : Cell :=
  (.sixNeg, ((if s then 4 else 2)*(d:ℤ)-3*w).toNat)

def indexDeepBad (d : ℕ) (w : ℤ) (s near clean : Bool) : Finset Cell :=
  {indexDeepEight 6 d w} ∪ (if near then ∅ else {indexDeepEight 2 d w}) ∪
    (if clean then ∅ else {indexDeepCubicPrior d w s})

def indexDeepBill (near clean : Bool) : ℕ := 1 + (if near then 0 else 1) + (if clean then 0 else 1)

theorem indexDeepBad_card (d : ℕ) (w : ℤ) (s near clean : Bool) :
    (indexDeepBad d w s near clean).card ≤ indexDeepBill near clean := by
  unfold indexDeepBad indexDeepBill
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (by simp) ?_)) ?_)
  · cases near <;> simp
  · cases clean <;> simp

private theorem indexDeep_six4_unit (h : IndexRootParameters p e d) (w : ℤ) (s : Bool) (r : ℕ)
    (hr : allowed .sixNeg r) (hR : (r:ℤ)=4*d-3*w) (hp : indexEndPhase w s) :
    IsUnit (indexEval p e d (w,s) (poly .sixNeg r)) := by
  have hd := h.d_pos
  have he := hr.2
  have hw := indexEndPhase_even hp
  have hs : s=false := by
    rcases hp with hh|hh
    · omega
    · exact hh.2
  subst s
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

private theorem indexDeep_six5_unit (h : IndexRootParameters p e d) (w : ℤ) (s : Bool) (r : ℕ)
    (hr : allowed .sixNeg r) (hR : (r:ℤ)=5*d-3*w) :
    IsUnit (indexEval p e d (w,s) (poly .sixNeg r)) := by
  have hd := h.d_pos
  have he := hr.2
  apply indexEval_unit_of_parent_power w s hr 2
  rw [indexParentEval h]
  simp only [indexParentDegree,Mode.slope,split,minus,ite_false,Mode.positive,
    Bool.false_eq_true,Nat.reduceMul,Nat.reduceDiv,add_zero]
  rw [← pow_mul,show (3*2:ℕ)=2*3 by decide,indexPoint_power_even,indexZPower_pow]
  apply indexZPower_sub_unit h
  apply indexNoRankBetween d 2 _ (by omega) <;> omega

private theorem indexDeep_eight8_unit (h : IndexRootParameters p e d) (w : ℤ) (s : Bool) (r : ℕ)
    (hr : allowed .eightNeg r) (hR : (r:ℤ)=8*d-4*w) :
    IsUnit (indexEval p e d (w,s) (poly .eightNeg r)) := by
  have hd := h.d_pos
  have he : 4 ∣ r := by omega
  apply indexEval_unit_of_parent_power w s hr 1
  rw [indexParentEval h]
  simp only [pow_one,indexParentDegree,Mode.slope,split,minus,he,ite_true,decide_true,
    Mode.positive,Bool.false_eq_true,ite_false,Nat.reduceMul,Nat.reduceDiv]
  rw [show (4:ℕ)=2*2 by decide,indexPoint_power_even]
  apply indexZPower_sub_unit h
  apply indexNoRankBetween d 2 _ (by omega) <;> omega

private theorem indexDeep_six3_unit (h : IndexRootParameters p e d) (w : ℤ) (s : Bool) (r : ℕ)
    (hr : allowed .sixNeg r) (hR : (r:ℤ)=3*d-3*w) :
    IsUnit (indexEval p e d (w,s) (poly .sixNeg r)) := by
  have hd := h.d_pos
  have he := hr.2
  apply indexEval_unit_of_parent_power w s hr 2
  rw [indexParentEval h]
  simp only [indexParentDegree,Mode.slope,split,minus,ite_false,Mode.positive,
    Bool.false_eq_true,Nat.reduceMul,Nat.reduceDiv,add_zero]
  rw [← pow_mul,show (3*2:ℕ)=2*3 by decide,indexPoint_power_even,indexZPower_pow]
  apply indexZPower_sub_unit h
  apply indexNoRankBetween d 1 _ (by omega) <;> omega

theorem indexDeep_band (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s near clean : Bool) (hw : w%2=0) (hT : clean=true → indexTailEightPhase d w s)
    (hLo : 12*w+24 ≤ 8*(d:ℤ)) (m : Mode) (r : ℕ)
    (hr : allowed m r) (hs : m.positive = false)
    (hl : 4*(d:ℤ)-400 ≤ indexGateCenter m r w) (hu : indexGateCenter m r w ≤ 24*(d:ℤ))
    (hn : near=true → 8*(d:ℤ)-400 ≤ indexGateCenter m r w)
    (hne : (m,r) ≠ IndexFamily.fifth.negCell d w) :
    IndexDeepMatch p e d (w,s) ((2*(d:ℤ)-w)/2).toNat (indexDeepBad d w s near clean) (m,r) := by
  unfold IndexDeepMatch
  by_cases hRank : (2*(d:ℤ)) ∣ indexGateNumerator m r w
  · obtain ⟨l,hlr⟩ := hRank
    have hc := indexGateCenter_eq m r d w l hlr
    have hL := index_band_integer (show 400 < (d:ℤ) by exact_mod_cast hd) (hc ▸ hl)
      (show _ ≤ 24*(d:ℤ)+400 from by omega)
    cases m <;> try contradiction
    case sixNeg =>
      norm_num [indexGateNumerator,Mode.slope,Mode.positive] at hlr hL
      have hR : (r:ℤ)=l*d-3*w := by
        apply mul_left_cancel₀ (a:=(2:ℤ)) (by decide)
        linear_combination hlr
      have h4 := hr.2
      rcases (show l=1 ∨ l=2 ∨ l=3 ∨ l=4 ∨ l=5 ∨ l=6 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
      · left
        apply indexEval_unit_of_parent_power w s hr 2
        rw [indexParentEval h]
        simp only [indexParentDegree,Mode.slope,split,minus,ite_false,Mode.positive,
          Bool.false_eq_true,Nat.reduceMul,Nat.reduceDiv,add_zero]
        rw [← pow_mul,show (3*2:ℕ)=2*3 by decide,indexPoint_power_even,indexZPower_pow]
        apply indexZPower_sub_unit h
        apply indexNoRankBetween d 0 _ (by omega) <;> omega
      · by_cases hS : s=true
        · subst s
          exact Or.inl (indexTail_six_unit h w 2 r hr hR (Or.inl rfl) hw)
        have hC : clean=false := by
          cases clean
          · rfl
          have ht := hT rfl
          unfold indexTailEightPhase at ht
          rcases ht with ht|⟨ht,h'|h'⟩
          · omega
          · omega
          · exact (hS h'.2).elim
        right
        refine ⟨Finset.mem_union.mpr (Or.inr ?_),4,by decide,?_⟩
        · simp only [hC,Bool.false_eq_true,ite_false,Finset.mem_singleton,indexDeepCubicPrior,hS,Prod.mk.injEq,true_and]
          omega
        · change _ * 6 = _
          omega
      · exact Or.inl (indexDeep_six3_unit h w s r hr hR)
      · by_cases hS : indexEndPhase w s
        · exact Or.inl (indexDeep_six4_unit h w s r hr hR hS)
        have hC : clean=false := by
          cases clean
          · rfl
          · exact (hS (indexEndTriple_phase (hT rfl))).elim
        have hsign : s=true := by
          cases s
          · exact (hS (by unfold indexEndPhase; simp; omega)).elim
          · rfl
        right
        refine ⟨Finset.mem_union.mpr (Or.inr ?_),2,by decide,?_⟩
        · simp only [hC,Bool.false_eq_true,ite_false,Finset.mem_singleton,indexDeepCubicPrior,hsign,ite_true,Prod.mk.injEq,true_and]
          omega
        · change _ * 6 = _
          omega
      · exact Or.inl (indexDeep_six5_unit h w s r hr hR)
      · exact Or.inl (indexExclude_sixNeg_fifth h (by omega) w s r hr hR)
    case eightNeg =>
      have hn' (hN : near=true) := index_band_integer (show 400 < (d:ℤ) by exact_mod_cast hd)
        (hc ▸ hn hN) (show _ ≤ 24*(d:ℤ)+400 from by omega)
      norm_num [indexGateNumerator,Mode.slope,Mode.positive] at hlr hL hn'
      have hR : (r:ℤ)=l*d-4*w := by
        apply mul_left_cancel₀ (a:=(2:ℤ)) (by decide)
        linear_combination hlr
      rcases (show l=2 ∨ l=6 ∨ l=8 ∨ l=7 ∨ (l=3 ∨ l=4 ∨ l=5) by omega) with rfl|rfl|rfl|rfl|hh
      · have hn0 : near=false := by
          cases near
          · rfl
          · specialize hn' rfl
            omega
        right
        refine ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr ?_))),6,by decide,?_⟩
        · simp only [hn0,Bool.false_eq_true,ite_false,Finset.mem_singleton,indexDeepEight,Prod.mk.injEq,true_and]
          omega
        · change _ * 8 = _
          omega
      · right
        refine ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl ?_))),2,by decide,?_⟩
        · simp only [Finset.mem_singleton,indexDeepEight,Prod.mk.injEq,true_and]
          omega
        · change _ * 8 = _
          omega
      · exact Or.inl (indexDeep_eight8_unit h w s r hr hR)
      · exact Or.inl (indexExclude_eightNeg h w 7 s r hr (Or.inr rfl) hR)
      · exact Or.inl (indexTail_eight_unit h w _ s r hr hR hh)
    case oneNeg =>
      norm_num [indexGateNumerator,Mode.slope,Mode.positive] at hlr hL
      have hA : l=1 := by omega
      subst l
      exfalso
      apply hne
      refine Prod.ext (show Mode.oneNeg = (IndexFamily.fifth.negCell d w).1 from rfl) ?_
      change r = ((2*(d:ℤ)-w)/2).toNat
      omega
  · exact Or.inl (indexEval_unit_of_not_rank h _ hr hRank)


theorem indexDeep_earlier (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s near clean : Bool) (hw : w%2=0)
    (hT : clean=true → indexTailEightPhase d w s)
    (hLo : 12*w+24 ≤ 8*(d:ℤ)) (hHi : near=false → 12*w+24 ≤ 3*(d:ℤ))
    {i : IndexCellNumber n} (hi : indexCells n i = IndexFamily.fifth.negCell d w)
    (j : IndexCellNumber n) (hj : j ∈ indexEarlierHigh (indexCells n) i (indexDeepStart d w near)) :
    IndexDeepMatch p e d (w,s) (indexCells n i).2 (indexDeepBad d w s near clean) (indexCells n j) := by
  obtain ⟨hJ,hHeight⟩ := Finset.mem_filter.mp hj
  obtain ⟨hji,hs⟩ := (Finset.mem_filter.mp hJ).2
  rw [hi,IndexFamily.negCell_sign] at hs
  have hspan := indexSpan_earlier n hJ
  rw [hi,indexSpan_negCell .fifth d w (by change 12*w<24*(d:ℤ);omega) hw] at hspan
  change _ ≤ 24*(d:ℤ)-12*w at hspan
  have hc := indexGateCenter_eq_span (indexCells n j) w
  simp only [hs,Bool.false_eq_true,ite_false] at hc
  have hDepth := (indexSpan_height (indexCells n j)).1
  have hNear : near=true → 8*(d:ℤ)-400 ≤ indexGateCenter (indexCells n j).1 (indexCells n j).2 w := by
    intro hN
    subst near
    change indexEndTripleTrim d w < _ at hHeight
    have htrim := indexTrim_bounds (8*(d:ℤ)-12*w) (by omega)
    change 48*(indexEndTripleTrim d w:ℤ) ≤ _ ∧ _ < 48*((indexEndTripleTrim d w:ℤ)+6) at htrim
    omega
  have hLow : 4*(d:ℤ)-400 ≤ indexGateCenter (indexCells n j).1 (indexCells n j).2 w := by
    cases near
    · specialize hHi rfl
      change indexOriginSplit d w < _ at hHeight
      have htrim := indexTrim_bounds (4*(d:ℤ)-12*w) (by omega)
      change 48*(indexOriginSplit d w:ℤ) ≤ _ ∧ _ < 48*((indexOriginSplit d w:ℤ)+6) at htrim
      omega
    · specialize hNear rfl
      omega
  have hne : indexCells n j ≠ IndexFamily.fifth.negCell d w :=
    fun hh => hji.ne (indexCells_inj n (hh.trans hi.symm))
  have hU : indexGateCenter (indexCells n j).1 (indexCells n j).2 w ≤ 24*(d:ℤ) := by omega
  rw [hi]
  exact indexDeep_band h hd w s near clean hw hT hLo (indexCells n j).1 (indexCells n j).2
    (indexCells_allowed n j) hs hLow hU hNear hne

end FibFrame.Gates
