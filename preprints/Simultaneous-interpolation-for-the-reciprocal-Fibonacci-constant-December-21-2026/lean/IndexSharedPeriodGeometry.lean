module

public import IndexOriginPositive
public import IndexTailBand

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass FibonacciSpacing
namespace FibFrame.Gates

variable {p e d n : ℕ}

def indexSharedSixCell (d : ℕ) (w : ℤ) : Cell := (.sixNeg,(2*(d:ℤ)-3*w).toNat)

theorem indexSharedSix_span (d : ℕ) (w : ℤ) (hw : 12*w < 8*(d:ℤ)) :
    indexSpan (indexSharedSixCell d w) = 8*(d:ℤ)-12*w := by
  norm_num [indexSpan,indexSharedSixCell,Mode.slope]
  omega

theorem indexSharedSix_root (h : IndexRootParameters p e d) (w : ℤ)
    (hw : w%2=0) (hp : (w/2-(d:ℤ))%2=0) (hl : 12*w+24 ≤ 3*(d:ℤ)) :
    indexEval p e d (w,false) (indexGate (indexSharedSixCell d w)) = 0 := by
  let r := (2*(d:ℤ)-3*w).toNat
  have hd := h.d_pos
  have hr : 0 < r := by dsimp [r]; omega
  have hR : (r:ℤ) = 2*d-3*w := Int.toNat_of_nonneg (by omega)
  have he : 4 ∣ r := by omega
  change indexEval p e d (w,false) (poly .sixNeg r) = 0
  apply indexRoot_of_parent (hr := ⟨hr,he⟩)
  · rw [indexParentEval h]
    simp only [indexParentDegree,Mode.slope,split,minus,ite_false,Mode.positive,Bool.false_eq_true,
      Nat.reduceMul,Nat.reduceDiv,add_zero]
    rw [indexPoint_power (j:=3*(w/2)) _ _ _ (by omega)]
    have h₃ : decide (Odd (3:ℕ)) = true := by decide
    simp only [Bool.not_false,h₃,Bool.true_and]
    rw [indexZPower_signed h,ite_eq_left rfl]
    exact indexZPower_eq h _ _ ⟨0,by omega⟩
  · intro hc
    rw [indexGateCoeffEval h]
    have hc₀ : r % 3 = 0 := by simpa [cut,Mode.slope] using hc
    simp only [step,divisor,Mode.slope,split,minus,hc,ite_true,ite_false,Mode.positive,
      Bool.false_eq_true,Nat.reduceMul,Nat.reduceDiv,add_zero]
    rw [indexPoint_power (j:=w/2) _ _ _ (by omega)]
    have h₁ : decide (Odd (1:ℕ)) = true := by decide
    simp only [Bool.not_false,h₁,Bool.true_and]
    rw [indexZPower_signed h,ite_eq_left rfl]
    apply indexZPower_sub_unit h
    apply indexNoRankBetween d (-1) _ (by omega) <;> omega

theorem indexSharedSix_last (h : IndexRootParameters p e d) (hd : 400 < d) (w : ℤ)
    (hw : w%2=0) (hr : 12*w+24 ≤ 3*(d:ℤ)) :
    let k := indexOriginSplit d w
    let B := indexSharedSixCell d w
    let H := height B.1 B.2
    k ≤ H ∧ (indexTail false k (H-k)).map (indexEval p e d (w,false)) = indexZeroBlock := by
  dsimp only
  let k := indexOriginSplit d w
  let A := IndexFamily.firstEven.negCell d w
  let B := indexSharedSixCell d w
  let J := height A.1 A.2
  let H := height B.1 B.2
  have hA := indexSpan_height A
  rw [show A = _ from rfl,indexSpan_negCell .firstEven d w
    (by change 12*w < 6*(d:ℤ); omega) hw] at hA
  change 48*((J:ℤ)-2) ≤ 6*(d:ℤ)-12*w ∧ 6*(d:ℤ)-12*w < 48*((J:ℤ)-1) at hA
  have hB := indexSpan_height B
  rw [show B = _ from rfl,indexSharedSix_span d w (by omega)] at hB
  change 48*((H:ℤ)-2) ≤ 8*(d:ℤ)-12*w ∧ 8*(d:ℤ)-12*w < 48*((H:ℤ)-1) at hB
  have hJH : J ≤ H := by omega
  obtain ⟨hk,hZ⟩ := indexNeg_short_tail h (by omega) .firstEven w false hw
    (by change 12*w+24 ≤ 4*(d:ℤ); omega) (by change 12*w < 6*(d:ℤ); omega)
  change k ≤ J at hk
  change (indexTail false k (J-k)).map (indexEval p e d (w,false)) = indexZeroBlock at hZ
  refine ⟨hk.trans hJH,?_⟩
  change (indexTail false k (H-k)).map (indexEval p e d (w,false)) = _
  rw [show H-k=(J-k)+(H-J) by omega,indexTail_add,Block.map_mul,hZ,indexBlock_zero_mul]

private theorem indexSharedSix_late_band (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (m : Mode) (r : ℕ) (hr : allowed m r) (hs : m.positive = false)
    (hlo : 6*(d:ℤ)+400 < indexGateCenter m r w) (hhi : indexGateCenter m r w ≤ 8*(d:ℤ)) :
    IsUnit (indexEval p e d (w,false) (poly m r)) ∨ (m,r) = indexSharedSixCell d w := by
  by_cases hRank : (2*(d:ℤ)) ∣ indexGateNumerator m r w
  · obtain ⟨l,hlr⟩ := hRank
    have hc := indexGateCenter_eq m r d w l hlr
    have hL := index_band_integer (show 400 < (d:ℤ) by exact_mod_cast hd)
      (show 6*(d:ℤ)-400 ≤ _ from by rw [← hc]; omega)
      (show _ ≤ 8*(d:ℤ)+400 from by rw [← hc]; omega)
    rw [hc] at hlo hhi
    cases m <;> try contradiction
    case sixNeg =>
      norm_num [Mode.slope,indexGateNumerator,Mode.positive] at hL hlr hlo hhi
      have hh : l=2 := by omega
      subst l
      right
      refine Prod.ext rfl ?_
      change r = (2*(d:ℤ)-3*w).toNat
      omega
    case eightNeg =>
      norm_num [Mode.slope,indexGateNumerator,Mode.positive] at hL hlr hlo hhi
      rcases (show l=2 ∨ l=3 by omega) with rfl|rfl
      · omega
      · exact Or.inl (indexTail_eight_unit h w 3 false r hr (by omega) (by omega))
    case oneNeg =>
      norm_num [Mode.slope] at hL
      omega
  · exact Or.inl (indexEval_unit_of_not_rank h _ hr hRank)

theorem indexSharedSix_earlier (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (hl : 12*w+24 ≤ 3*(d:ℤ)) {i j : IndexCellNumber n}
    (hi : indexCells n i = indexSharedSixCell d w)
    (hj : j ∈ indexEarlier (indexCells n) i)
    (hlo : -400 ≤ 12*w+indexSpan (indexCells n j)) :
    IsUnit (indexEval p e d (w,false) (indexGate (indexCells n j))) ∨
      indexCells n j = IndexFamily.firstEven.negCell d w ∨ indexCells n j = originOneCell w := by
  obtain ⟨hji,hs⟩ := (Finset.mem_filter.mp hj).2
  rw [hi] at hs
  change (indexCells n j).1.positive = false at hs
  have hspan := indexSpan_earlier n hj
  rw [hi,indexSharedSix_span d w (by omega)] at hspan
  have hCenter := indexGateCenter_eq_span (indexCells n j) w
  simp only [hs,Bool.false_eq_true,ite_false] at hCenter
  by_cases hSmall : indexGateCenter (indexCells n j).1 (indexCells n j).2 w ≤ 6*(d:ℤ)+400
  · exact indexOrigin_band h hd w false _ _ (indexCells_allowed n j) hs (by omega) hSmall
  · rcases indexSharedSix_late_band h hd w _ _ (indexCells_allowed n j) hs (by omega) (by omega) with hu|he
    · exact Or.inl hu
    · exact (hji.ne (indexCells_inj n (he.trans hi.symm))).elim

end FibFrame.Gates
