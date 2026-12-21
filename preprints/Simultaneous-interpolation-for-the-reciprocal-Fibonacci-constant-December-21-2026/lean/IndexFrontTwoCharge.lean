module

public import IndexPlusMiddleCredit

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass FibonacciSpacing
namespace FibFrame.Gates

variable {p e d n : ℕ}

def indexFrontTwoRem (d : ℕ) (w : ℤ) : ℤ := w-d
def indexFrontTwoCell (d : ℕ) (w : ℤ) : Cell := (.twoPos,(indexFrontTwoRem d w).toNat)
def indexFrontTwoWindowLo (n d : ℕ) : ℝ := (16:ℝ)*d/12+2*(Mode.sixPos.cutoff:ℝ)*n+2
def indexFrontTwoWindowHi (n d : ℕ) : ℝ := (d:ℝ)+2*(Mode.twoPos.cutoff:ℝ)*n

theorem indexFrontTwo_room (n d : ℕ) (w : ℤ)
    (hLo : indexFrontTwoWindowLo n d ≤ (w:ℝ)) : 16*(d:ℤ)+24 ≤ 12*w := by
  have hB : 0 ≤ (Mode.sixPos.cutoff:ℝ)*n :=
    mul_nonneg (cutoff_range _).1.le (Nat.cast_nonneg n)
  have hh : 16*(d:ℝ)+24 ≤ 12*(w:ℝ) := by unfold indexFrontTwoWindowLo at hLo; linarith only [hLo,hB]
  exact_mod_cast hh

theorem indexFrontTwo_rem_pos (d : ℕ) (w : ℤ) (hw : (d:ℤ)<w) : 0 < indexFrontTwoRem d w := by
  unfold indexFrontTwoRem
  omega

theorem indexFrontTwo_allowed (d : ℕ) (w : ℤ) (hw : (d:ℤ)<w) (hphase : (w-d)%4=2) :
    allowed (indexFrontTwoCell d w).1 (indexFrontTwoCell d w).2 := by
  have hR := indexFrontTwo_rem_pos d w hw
  change 0 < (indexFrontTwoRem d w).toNat ∧ (indexFrontTwoRem d w).toNat % 4 = 2
  unfold indexFrontTwoRem at hR ⊢
  omega

theorem indexFrontTwo_span (d : ℕ) (w : ℤ) (hw : (d:ℤ)<w) :
    indexSpan (indexFrontTwoCell d w) = 12*w-12*d := by
  have hR := Int.toNat_of_nonneg (indexFrontTwo_rem_pos d w hw).le
  simp only [indexSpan,indexFrontTwoCell,Mode.slope,Nat.reduceDiv,Nat.cast_ofNat]
  rw [hR]
  unfold indexFrontTwoRem
  ring

theorem indexFrontTwo_mem (n d : ℕ) (w : ℤ) (hp : (w-d)%4=2)
    (hLo : indexFrontTwoWindowLo n d ≤ (w:ℝ)) (hHi : (w:ℝ) ≤ indexFrontTwoWindowHi n d) :
    indexFrontTwoCell d w ∈ cells n := by
  have hR := indexFrontTwo_room n d w hLo
  have hw : (d:ℤ)<w := by omega
  refine mem_cells_real.mpr ⟨indexFrontTwo_allowed d w hw hp,?_⟩
  have hr := Int.toNat_of_nonneg (indexFrontTwo_rem_pos d w hw).le
  have he : ((indexFrontTwoCell d w).2:ℝ) = (w:ℝ)-(d:ℝ) := by
    change (((indexFrontTwoRem d w).toNat:ℕ):ℝ) = _
    unfold indexFrontTwoRem at hr
    exact_mod_cast hr
  unfold indexFrontTwoWindowHi at hHi
  change ((indexFrontTwoCell d w).2:ℝ) ≤ 2*(Mode.twoPos.cutoff:ℝ)*n
  linarith only [he,hHi]

theorem indexFrontTwo_root (h : IndexRootParameters p e d) (w : ℤ) (s : Bool)
    (hw : (d:ℤ)<w) (hp : (w-d)%4=2) :
    indexEval p e d (w,s) (indexGate (indexFrontTwoCell d w)) = 0 := by
  have hA : allowed .twoPos (indexFrontTwoRem d w).toNat := indexFrontTwo_allowed d w hw hp
  have hr : (((indexFrontTwoRem d w).toNat:ℕ):ℤ)=w-d :=
    Int.toNat_of_nonneg (indexFrontTwo_rem_pos d w hw).le
  change indexEval p e d (w,s) (poly .twoPos (indexFrontTwoRem d w).toNat) = 0
  apply indexRoot_of_parent (hr := hA)
  · rw [indexParentEval h]
    simp only [indexParentDegree,Mode.slope,split,minus,Mode.positive,ite_true,
      Nat.reduceMul,Nat.reduceDiv]
    rw [show (2:ℕ)=2*1 by decide,indexPoint_power_even]
    exact indexZPower_eq h _ _ ⟨1,by
      have hh := hA.2
      change (indexFrontTwoRem d w).toNat % 4=2 at hh
      omega⟩
  · intro hc
    cases hc

/-- The fourth crossing product is independent of label phase. -/
theorem indexFrontTwo_fourth (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (H : ℕ)
    (hLo : 12*w+24 ≤ 15*(d:ℤ)) (hHi : 16*(d:ℤ)+24 ≤ 12*(w+4*(H:ℤ))) :
    indexGateProduct (indexRootReduce p e d) (indexRootPoint p e d w s) H = indexZeroBlock := by
  let K := (5*(d:ℤ)-4*w-2)/16
  have hK : 0 ≤ K := by dsimp [K]; omega
  let l := K.toNat
  have hl : (l:ℤ)=K := Int.toNat_of_nonneg hK
  let W := w+4*(l:ℤ)
  have hj : 2 ≤ 5*(d:ℤ)-4*W ∧ 5*(d:ℤ)-4*W ≤ 17 := by dsimp [W,K] at *; omega
  have hi : 1 ≤ 4*(d:ℤ)-3*W := by omega
  let i := (4*(d:ℤ)-3*W).toNat
  let j := (5*(d:ℤ)-4*W).toNat
  have hia : (i:ℤ)=4*d-3*W := Int.toNat_of_nonneg (by omega)
  have hja : (j:ℤ)=5*d-4*W := Int.toNat_of_nonneg (by omega)
  let r := (i+11)/12
  have hlen : l+r ≤ H := by dsimp [W,r] at *; omega
  have hPair : IndexPairWitness d W r :=
    .fourth i j ⟨by omega,by dsimp [r]; omega,by dsimp [r]; omega⟩
      ⟨by omega,by omega,by dsimp [r]; omega⟩ hia hja
  exact indexRootProduct_slice h (by omega) w s l r H hlen hPair

theorem indexFrontTwo_tail (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hHi : 16*(d:ℤ)+24 ≤ 12*w) :
    let k := indexTrim (12*w-16*d)
    let H := height (indexFrontTwoCell d w).1 (indexFrontTwoCell d w).2
    k ≤ H ∧ (indexTail true k (H-k)).map (indexEval p e d (w,s)) = indexZeroBlock := by
  dsimp only
  let k := indexTrim (12*w-16*d)
  let H := height (indexFrontTwoCell d w).1 (indexFrontTwoCell d w).2
  have hS := indexSpan_height (indexFrontTwoCell d w)
  rw [indexFrontTwo_span d w (by omega)] at hS
  change 48*((H:ℤ)-2) ≤ _ ∧ _ < 48*((H:ℤ)-1) at hS
  have hK := indexTrim_bounds (12*w-16*d) (by omega)
  change 48*(k:ℤ) ≤ _ ∧ _ < 48*((k:ℤ)+6) at hK
  have hk : k ≤ H := by omega
  refine ⟨hk,?_⟩
  rw [indexTail_at_forward h,Nat.add_sub_of_le hk]
  apply indexFrontTwo_fourth h hd _ s (H-k) <;> omega

private theorem indexFrontTwo_cutoffs (m : Mode) (hm : m.positive = true) (h₂ : m ≠ .twoPos) :
    (m.cutoff:ℝ) ≤ (Mode.sixPos.cutoff:ℝ) := by
  cases m <;> try contradiction
  all_goals norm_num [Mode.cutoff,Numeric.a,Numeric.b,Numeric.u,Numeric.i]

theorem indexFrontTwo_band (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (D : ℤ) (hD : D < 24)
    (hW : (D:ℝ)*d/12+2*(Mode.sixPos.cutoff:ℝ)*n+2 ≤ (w:ℝ))
    (m : Mode) (r : ℕ) (hr : (m,r) ∈ cells n) (hpos : m.positive = true)
    (hL : 12*(d:ℤ) ≤ indexGateCenter m r w) (hU : indexGateCenter m r w ≤ D*(d:ℤ)+400) :
    IsUnit (indexEval p e d (w,s) (poly m r)) ∨ (m,r) = indexFrontTwoCell d w := by
  by_cases hRank : (2*(d:ℤ)) ∣ indexGateNumerator m r w
  · obtain ⟨l,hlr⟩ := hRank
    have hc := indexGateCenter_eq m r d w l hlr
    have hB := index_band_integer (show 400 < (d:ℤ) by exact_mod_cast hd)
      (show 12*(d:ℤ)-400 ≤ (((24/m.slope:ℕ):ℤ)*l)*d from by omega)
      (hc ▸ hU)
    have hu : indexGateCenter m r w ≤ D*(d:ℤ) := by
      rw [hc]
      exact mul_le_mul_of_nonneg_right hB.2 (by omega)
    by_cases hm : m = .twoPos
    · subst m
      right
      refine Prod.ext rfl ?_
      change r = (indexFrontTwoRem d w).toNat
      change 12 ≤ 12*l ∧ 12*l ≤ D at hB
      have he : l=1 := by omega
      subst l
      norm_num [indexGateNumerator,Mode.positive,Mode.slope,indexFrontTwoRem] at hlr ⊢
      omega
    · exfalso
      have hcap := (mem_cells_real.mp hr).2
      have hcut := mul_le_mul_of_nonneg_right (indexFrontTwo_cutoffs m hpos hm) (Nat.cast_nonneg n)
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
      have hy : 12*(w:ℝ)-(indexSpan (m,r):ℝ) ≤ (D:ℝ)*(d:ℝ) := by
        have hz : 12*w-indexSpan (m,r) ≤ D*(d:ℤ) := by omega
        exact_mod_cast hz
      linarith only [hW,hs,hcut,hy]
  · exact Or.inl (indexEval_unit_of_not_rank h _ (mem_cells_real.mp hr).1 hRank)

set_option maxHeartbeats 700000 in
theorem indexFront_two_charge (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hp : (w-d)%4=2) (hLo : indexFrontTwoWindowLo n d ≤ (w:ℝ))
    (i : IndexCellNumber n) (hi : indexCells n i = indexFrontTwoCell d w) :
    IndexCharged (indexCells n) i p e d (w,s) := by
  let k := indexTrim (12*w-16*d)
  let H := height (indexCells n i).1 (indexCells n i).2
  have hRoom := indexFrontTwo_room n d w hLo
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
    rcases indexFrontTwo_band h hd w s 16 (by decide) hLo (indexCells n j).1 (indexCells n j).2 hMem hsign (by omega) (by omega) with hU|he
    · exact hU
    · exact (hjs.ne (indexCells_inj n (he.trans hi.symm))).elim

end FibFrame.Gates
