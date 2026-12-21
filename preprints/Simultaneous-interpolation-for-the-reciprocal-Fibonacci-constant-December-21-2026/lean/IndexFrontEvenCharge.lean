module

public import IndexFrontTwoCharge

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass FibonacciSpacing
namespace FibFrame.Gates

variable {p e d n : ℕ}

def indexFrontEvenWindowLo (n d : ℕ) : ℝ :=
  (16:ℝ)*d/12+2*(Mode.sixOther.cutoff:ℝ)*n+2

theorem indexFrontEven_room (n d : ℕ) (w : ℤ)
    (hLo : indexFrontEvenWindowLo n d ≤ (w:ℝ)) : 16*(d:ℤ)+24 ≤ 12*w := by
  have hB : 0 ≤ (Mode.sixOther.cutoff:ℝ)*n :=
    mul_nonneg (cutoff_range _).1.le (Nat.cast_nonneg n)
  have hh : 16*(d:ℝ)+24 ≤ 12*(w:ℝ) := by unfold indexFrontEvenWindowLo at hLo; linarith only [hLo,hB]
  exact_mod_cast hh

theorem indexFrontEven_six_middle (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hw : (w-d)%4=2) (r : ℕ) (hR : (r:ℤ)=3*w-3*d) :
    IsUnit (indexEval p e d (w,s) (poly .sixPos r)) := by
  have he : 2 ∣ r := by omega
  have hc : cut .sixPos r = true := by
    have h₃ : r%3=0 := by omega
    simp [cut,Mode.slope,h₃]
  apply indexEval_unit_cubic h (by omega) w s hc
  rw [indexGateCoeffEval h]
  simp only [step,divisor,Mode.slope,split,minus,he,hc,ite_true,decide_true,Mode.positive,
    Nat.reduceMul,Nat.reduceDiv]
  rw [show (2:ℕ)=2*1 by decide,indexPoint_power_even,indexZPower_pow,indexZPower_pow]
  exact indexZPower_eq h _ _ ⟨2,by omega⟩

private theorem indexFrontEven_cutoff_unit (n d : ℕ) (m : Mode) (r : ℕ) (w : ℤ)
    (hr : (m,r) ∈ cells n) (hpos : m.positive = true)
    (hW : indexFrontEvenWindowLo n d ≤ (w:ℝ))
    (hu : indexGateCenter m r w ≤ 16*(d:ℤ))
    (hcut : (m.cutoff:ℝ) ≤ (Mode.sixOther.cutoff:ℝ)) : False := by
  have hcap := (mem_cells_real.mp hr).2
  have hI := mul_le_mul_of_nonneg_right hcut (Nat.cast_nonneg n)
  have hG := indexGateCenter_eq_span (m,r) w
  simp only [hpos,ite_true] at hG
  have hs : (indexSpan (m,r):ℝ) ≤ 24*(m.cutoff:ℝ)*n := by
    have he : (indexSpan (m,r):ℝ) = (24:ℝ)/(m.slope:ℝ)*r := by
      cases m <;> norm_num [indexSpan,Mode.slope]
    rw [he]
    have h₀ : 0 < (m.slope:ℝ) := by exact_mod_cast (slope_range m).1
    have hh := mul_le_mul_of_nonneg_left hcap (show 0 ≤ (24:ℝ)/(m.slope:ℝ) by positivity)
    convert hh using 1
    field_simp
  have hy : 12*(w:ℝ)-(indexSpan (m,r):ℝ) ≤ 16*(d:ℝ) := by
    have hz : 12*w-indexSpan (m,r) ≤ 16*(d:ℤ) := by omega
    exact_mod_cast hz
  unfold indexFrontEvenWindowLo at hW
  linarith only [hW,hs,hI,hy]

theorem indexFrontEven_band (h : IndexRootParameters p e d) (hd : 400 < d) (hEven : d%2=0)
    (w : ℤ) (s : Bool) (hPhase : (w-d)%4=2) (hW : indexFrontEvenWindowLo n d ≤ (w:ℝ))
    (m : Mode) (r : ℕ) (hr : (m,r) ∈ cells n) (hpos : m.positive = true)
    (hL : 12*(d:ℤ) ≤ indexGateCenter m r w) (hU : indexGateCenter m r w ≤ 16*(d:ℤ)+400) :
    IsUnit (indexEval p e d (w,s) (poly m r)) ∨ (m,r) = indexFrontTwoCell d w := by
  by_cases hRank : (2*(d:ℤ)) ∣ indexGateNumerator m r w
  · obtain ⟨l,hlr⟩ := hRank
    have hc := indexGateCenter_eq m r d w l hlr
    have hB := index_band_integer (show 400 < (d:ℤ) by exact_mod_cast hd)
      (show 12*(d:ℤ)-400 ≤ (((24/m.slope:ℕ):ℤ)*l)*d from by omega) (hc ▸ hU)
    have hu : indexGateCenter m r w ≤ 16*(d:ℤ) := by
      rw [hc]
      exact mul_le_mul_of_nonneg_right hB.2 (by omega)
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
      exact (indexFrontEven_cutoff_unit n d .eightPos r w hr hpos hW hu
        (by norm_num [Mode.cutoff,Numeric.a,Numeric.i])).elim
    case sixOther =>
      exact (indexFrontEven_cutoff_unit n d .sixOther r w hr hpos hW hu le_rfl).elim
    case sixPos =>
      left
      change 12 ≤ 4*l ∧ 4*l ≤ 16 at hB
      have hl : l=3 ∨ l=4 := by omega
      norm_num [indexGateNumerator,Mode.positive,Mode.slope] at hlr
      rcases hl with rfl|rfl
      · exact indexFrontEven_six_middle h hd w s hPhase r (by omega)
      · exact indexExclude_sixPos h w 4 s r (mem_cells_real.mp hr).1.1 (by omega) (Or.inl rfl) (by omega)
  · exact Or.inl (indexEval_unit_of_not_rank h _ (mem_cells_real.mp hr).1 hRank)

set_option maxHeartbeats 700000 in
theorem indexFront_two_even_charge (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hEven : d%2=0) (hp : (w-d)%4=2) (hLo : indexFrontEvenWindowLo n d ≤ (w:ℝ))
    (i : IndexCellNumber n) (hi : indexCells n i = indexFrontTwoCell d w) :
    IndexCharged (indexCells n) i p e d (w,s) := by
  let k := indexTrim (12*w-16*d)
  let H := height (indexCells n i).1 (indexCells n i).2
  have hRoom := indexFrontEven_room n d w hLo
  have hw : (d:ℤ)<w := by omega
  obtain ⟨hk,hTail⟩ := indexFrontTwo_tail h hd w s hRoom
  have hk' : k ≤ H := by simpa [H,hi] using hk
  have hRoot := indexFrontTwo_root h w s hw hp
  refine indexGate_charge_short (indexCells_inj n) (indexCells_allowed n) i (w,s)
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
    have hC := indexGateCenter_eq_span (indexCells n j) w
    simp only [hsign,ite_true] at hC
    have hT : 12*w-16*d < 48*((k:ℤ)+6) := (indexTrim_bounds _ (by omega)).2
    have hS := (indexSpan_height (indexCells n j)).1
    have hMem : indexCells n j ∈ cells n := (indexOrder n j).property
    rcases indexFrontEven_band h hd hEven w s hp hLo (indexCells n j).1 (indexCells n j).2
        hMem hsign (by omega) (by omega) with hU|he
    · exact hU
    · exact (hjs.ne (indexCells_inj n (he.trans hi.symm))).elim

end FibFrame.Gates
