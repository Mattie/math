module

public import IndexEndDef
public import IndexPlusNegLabels
public import IndexChargeCubic

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates

variable {p e d n : ℕ}

def indexEndPhase (w : ℤ) (s : Bool) : Prop := w%4=2 ∨ w%4=0 ∧ s=false

theorem indexEndPhase_even {w : ℤ} {s : Bool} (h : indexEndPhase w s) : w%2=0 := by
  unfold indexEndPhase at h
  omega

private theorem indexEnd_six4_unit (h : IndexRootParameters p e d) (w : ℤ) (s : Bool) (r : ℕ)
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

private theorem indexEnd_six5_unit (h : IndexRootParameters p e d) (w : ℤ) (s : Bool) (r : ℕ)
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

private theorem indexEnd_eight8_unit (h : IndexRootParameters p e d) (w : ℤ) (s : Bool) (r : ℕ)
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

private theorem indexEnd_band (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hp : indexEndPhase w s) (m : Mode) (r : ℕ)
    (hr : allowed m r) (hs : m.positive = false)
    (hl : 15*(d:ℤ)-400 ≤ indexGateCenter m r w) (hu : indexGateCenter m r w ≤ 24*(d:ℤ)) :
    IsUnit (indexEval p e d (w,s) (poly m r)) ∨ (m,r) = indexPlusNegCell d w ∨
      (m,r) = IndexFamily.fifth.negCell d w := by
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
      rcases (show l=4 ∨ l=5 ∨ l=6 by omega) with rfl|rfl|rfl
      · exact Or.inl (indexEnd_six4_unit h w s r hr hR hp)
      · exact Or.inl (indexEnd_six5_unit h w s r hr hR)
      · exact Or.inl (indexExclude_sixNeg_fifth h (by omega) w s r hr hR)
    case eightNeg =>
      norm_num [indexGateNumerator,Mode.slope,Mode.positive] at hlr hL
      have hR : (r:ℤ)=l*d-4*w := by
        apply mul_left_cancel₀ (a:=(2:ℤ)) (by decide)
        linear_combination hlr
      rcases (show l=6 ∨ l=8 ∨ (l=5 ∨ l=7) by omega) with rfl|rfl|hl'
      · right; left
        refine Prod.ext (show Mode.eightNeg = (indexPlusNegCell d w).1 from rfl) ?_
        change r = (6*(d:ℤ)-4*w).toNat
        omega
      · exact Or.inl (indexEnd_eight8_unit h w s r hr hR)
      · exact Or.inl (indexExclude_eightNeg h w l s r hr hl' hR)
    case oneNeg =>
      norm_num [indexGateNumerator,Mode.slope,Mode.positive] at hlr hL
      have hA : l=1 := by omega
      subst l
      right; right
      refine Prod.ext (show Mode.oneNeg = (IndexFamily.fifth.negCell d w).1 from rfl) ?_
      change r = ((2*(d:ℤ)-w)/2).toNat
      omega
  · exact Or.inl (indexEval_unit_of_not_rank h _ hr hRank)

theorem indexEnd_earlier (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hp : indexEndPhase w s) (hR : 12*w < 24*(d:ℤ))
    {i j : IndexCellNumber n} (hi : indexCells n i = IndexFamily.fifth.negCell d w)
    (hj : j ∈ indexEarlier (indexCells n) i)
    (hLo : 15*(d:ℤ)-400 ≤ indexGateCenter (indexCells n j).1 (indexCells n j).2 w) :
    IsUnit (indexEval p e d (w,s) (indexGate (indexCells n j))) ∨ indexCells n j = indexPlusNegCell d w := by
  have hjs := (Finset.mem_filter.mp hj).2.1
  have hsign := (Finset.mem_filter.mp hj).2.2
  rw [hi,IndexFamily.negCell_sign] at hsign
  have hP : IndexFamily.fifth.parity w := indexEndPhase_even hp
  have hv := indexSpan_earlier n hj
  rw [hi,indexSpan_negCell IndexFamily.fifth d w hR hP] at hv
  have hc := indexGateCenter_eq_span (indexCells n j) w
  simp only [hsign,Bool.false_eq_true,ite_false] at hc
  rcases indexEnd_band h hd w s hp _ _ (indexCells_allowed n j) hsign hLo
    (by dsimp [IndexFamily.right] at hv; omega) with hU|he|he
  · exact Or.inl hU
  · exact Or.inr he
  · exact (hjs.ne (indexCells_inj n (he.trans hi.symm))).elim

end FibFrame.Gates
