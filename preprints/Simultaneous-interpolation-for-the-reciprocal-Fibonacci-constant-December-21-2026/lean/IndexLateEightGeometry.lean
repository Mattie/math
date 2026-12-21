module

public import IndexTailEight
public import IndexFrontTwoCharge

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates

variable {p e d n : ℕ}

def indexLateEightCubic (d : ℕ) (w : ℤ) : Cell := (.sixNeg,(4*(d:ℤ)-3*w).toNat)

theorem indexLateEight_root (h : IndexRootParameters p e d) (w : ℤ) (s : Bool)
    (hw : w%2=0) (hR : 12*w<18*(d:ℤ)) :
    indexEval p e d (w,s) (indexGate (indexPlusNegCell d w)) = 0 := by
  apply indexCharge_eightNeg h w s _ (indexPlusNegCell_allowed d w hR).1
  have hrem := indexPlusNegRem_pos d w hR
  dsimp [indexPlusNegCell,indexPlusNegRem] at *
  omega

theorem indexLateEight_band (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (hw : w%4=0) (m : Mode) (r : ℕ) (hr : allowed m r) (hs : m.positive=false)
    (hl : 8*(d:ℤ)-400 ≤ indexGateCenter m r w) (hu : indexGateCenter m r w ≤ 18*(d:ℤ)) :
    IsUnit (indexEval p e d (w,true) (poly m r)) ∨
      (m,r) = indexLateEightCubic d w ∨ (m,r) = indexPlusNegCell d w := by
  by_cases hRank : (2*(d:ℤ)) ∣ indexGateNumerator m r w
  · obtain ⟨l,hlr⟩ := hRank
    have hc := indexGateCenter_eq m r d w l hlr
    have hL := index_band_integer (show 400 < (d:ℤ) by exact_mod_cast hd) (hc ▸ hl)
      (show _ ≤ 18*(d:ℤ)+400 from by omega)
    cases m <;> try contradiction
    case sixNeg =>
      norm_num [indexGateNumerator,Mode.slope,Mode.positive] at hlr hL
      by_cases h4 : l=4
      · subst l
        right
        left
        refine Prod.ext rfl ?_
        change r=(4*(d:ℤ)-3*w).toNat
        omega
      · exact Or.inl (indexTail_six_unit h w l r hr
          (by apply mul_left_cancel₀ (a:=(2:ℤ)) (by decide); linear_combination hlr) (by omega) (by omega))
    case eightNeg =>
      norm_num [indexGateNumerator,Mode.slope,Mode.positive] at hlr hL
      by_cases h6 : l=6
      · subst l
        right
        right
        refine Prod.ext rfl ?_
        change r=(6*(d:ℤ)-4*w).toNat
        omega
      · exact Or.inl (indexTail_eight_unit h w l true r hr
          (by apply mul_left_cancel₀ (a:=(2:ℤ)) (by decide); linear_combination hlr) (by omega))
    case oneNeg => norm_num [Mode.slope] at hL; omega
  · exact Or.inl (indexEval_unit_of_not_rank h _ hr hRank)

theorem indexLateEight_earlier (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (hw : w%4=0) (hR : 12*w<18*(d:ℤ))
    {i j : IndexCellNumber n} (hi : indexCells n i=indexPlusNegCell d w)
    (hj : j ∈ indexEarlier (indexCells n) i)
    (hLo : 8*(d:ℤ)-400 ≤ indexGateCenter (indexCells n j).1 (indexCells n j).2 w) :
    IsUnit (indexEval p e d (w,true) (indexGate (indexCells n j))) ∨
      indexCells n j=indexLateEightCubic d w := by
  have hjs := (Finset.mem_filter.mp hj).2.1
  have hsign := (Finset.mem_filter.mp hj).2.2
  have hS : (indexPlusNegCell d w).1.positive=false := rfl
  rw [hi,hS] at hsign
  have hv := indexSpan_earlier n hj
  rw [hi,indexPlusNegCell_span d w hR] at hv
  have hc := indexGateCenter_eq_span (indexCells n j) w
  simp only [hsign,Bool.false_eq_true,ite_false] at hc
  rcases indexLateEight_band h hd w hw _ _ (indexCells_allowed n j) hsign hLo (by omega) with hu|hc|he
  · exact Or.inl hu
  · exact Or.inr hc
  · exact (hjs.ne (indexCells_inj n (he.trans hi.symm))).elim

theorem indexLateEight_split_bounds (d : ℕ) (w : ℤ) (hd : 400 < d)
    (hHi : 12*w+24 ≤ 9*(d:ℤ)) :
    let m := indexTailSixSplit d w
    let H := height (indexPlusNegCell d w).1 (indexPlusNegCell d w).2
    m ≤ H ∧ 9*(d:ℤ)+24 ≤ 12*(w+4*(m:ℤ)) ∧
      12*(w+4*(m:ℤ))+24 ≤ 15*(d:ℤ) ∧ 16*(d:ℤ)+24 ≤ 12*(w+4*(H:ℤ)) := by
  dsimp only
  have hm : (indexTailSixSplit d w:ℤ)=(12*(d:ℤ)-12*w+47)/48 := by
    unfold indexTailSixSplit
    exact Int.toNat_of_nonneg (by omega)
  have hH := indexSpan_height (indexPlusNegCell d w)
  rw [indexPlusNegCell_span d w (by omega)] at hH
  omega

theorem indexLateEight_last (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hHi : 12*w+24 ≤ 9*(d:ℤ)) :
    let m := indexTailSixSplit d w
    let H := height (indexPlusNegCell d w).1 (indexPlusNegCell d w).2
    m ≤ H ∧ (indexTail false m (H-m)).map (indexEval p e d (w,s)) = indexZeroBlock := by
  dsimp only
  obtain ⟨hm,_,hL,hR⟩ := indexLateEight_split_bounds d w hd hHi
  refine ⟨hm,?_⟩
  rw [indexTail_at_reverse h]
  rw [indexFrontTwo_fourth h hd _ s _ hL (by omega)]
  simp [Block.adj,indexZeroBlock]

end FibFrame.Gates
