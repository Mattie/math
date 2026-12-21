module

public import IndexDeepMerge
public import IndexDeepSixCharge
public import IndexLastCharge
public import IndexFourScoped
public import MassDeep
public import IndexEndTriple
public import IndexEndMiddle
public import IndexEndCharge
public import IndexTailEight
public import IndexSharedScoped
public import IndexMoreTriple
public import IndexHalfCharge

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciSpacing Filter
open scoped BigOperators goldenRatio
namespace FibFrame.Gates
def indexDeepCredit (n : ℕ) : Charges n :=
  indexFourScopedCredit n (indexDeepFirst n) (indexDeepSecond n) (indexDeepThird n) (indexLastFourthLabels n)

theorem indexDeepCredit_legal (n : ℕ) (hVU : (Numeric.v:ℝ) ≤ 7*(Numeric.u:ℝ)) :
    legal (indexDeepCredit n) := by
    refine indexFourScopedCredit_legal n _ _ _ _ indexDeepFirst_charged
      ?_ ?_ (fun h he hp hd i a => indexLast_fourth h he hp hd hVU i a)
      (indexDeepSecond_subset n) (indexDeepThird_subset n) (indexDeepFourth_subset n)
      (fun _ => indexDeepFirst_separated)
    · rintro p e d h he hp hd i ⟨w,s⟩ hm
      rcases Finset.mem_union.mp hm with hm|hb
      case inr => exact Or.inr (indexLast_second h he hp hd i _ hb)
      rcases Finset.mem_union.mp hm with hm|hb
      case inr => exact Or.inr (indexLateEightFarLabels_double h he indexPivotData hp hd
        (indexLateEightFarOtherSigns d) i _ hb)
      rcases Finset.mem_union.mp hm with hm|hb
      case inr => exact Or.inl (indexFrontDoubleLabels_charged h hd i _ hb)
      rcases Finset.mem_union.mp hm with hm|hb
      case inr =>
        obtain ⟨hi,hw,hhi,hg,hcap⟩ := indexEndWideLabels_conditions hb
        right
        rcases hg with hl|hl
        · exact indexEnd_oneNeg_twice h he hd w s hw hl hi
        · exact indexEnd_oneNeg_middle_twice h he indexPivotData hp hd w s hw hl hhi hcap hi
      left
      rcases (Finset.mem_union.mp hm).symm with ht|hm
      · rcases Finset.mem_union.mp ht with ht|ht
        · obtain ⟨hi,rfl,hw,hHi,hG,hc⟩ := indexTailLabels_conditions ht
          exact indexTail_sixNeg_twice h indexPivotData hp hd w hw hHi hG hc hi
        · obtain ⟨hf,hHi,hG,hc,hi⟩ := indexTailEight_mem_conditions ht
          exact indexTail_eightNeg_twice h indexPivotData hp hd w s hf hHi hG hc hi
      rcases Finset.mem_union.mp hm with hh|hm
      · obtain ⟨hi,hw,hl,hr,hc⟩ := indexTwoLabels_conditions hh
        exact indexOrigin_twice h indexPivotData hp hd w s hw hl hr hc hi
      rcases Finset.mem_union.mp hm with hh|hh
      · obtain ⟨hi,hw,hr,hg,hc⟩ := oddLabels_mem hh
        exact indexHalf_first_twice h indexPivotData hp hd w s hw
          (by simpa [oddBase] using hr) (by simpa [oddGuard,oddBase] using hg)
          (by simpa [oddBase] using hc) hi
      · obtain ⟨hi,hw,hr,hg,hc⟩ := oddLabels_mem hh
        exact indexHalf_third_twice h indexPivotData hp hd w s hw
          (by simpa [oddBase] using hr) (by simpa [oddGuard,oddBase] using hg)
          (by simpa [oddBase] using hc) hi
    · rintro p e d h he hp hd i ⟨w,s⟩ hm
      rcases Finset.mem_union.mp hm with hm|hb
      case inr => exact indexLast_third h he hp hd hVU i _ hb
      rcases Finset.mem_union.mp hm with hm|hb
      case inr =>
        obtain ⟨hi,rfl,hw,hL,hR,hCap⟩ := indexDeepSixLabels_conditions hb
        exact indexDeepSix_triple h he indexPivotData hp hd w hw hL hR hCap hi
      rcases Finset.mem_union.mp hm with hm|hb
      case inr => exact indexLateEightFarCleanLabels_triple h he indexPivotData hp hd i _ hb
      rcases Finset.mem_union.mp hm with hm|hEnd
      case inr =>
        obtain ⟨hw,hl,hi⟩ := indexEndTripleLabels_conditions hEnd
        exact indexEnd_oneNeg_triple h he hd w s hw hl hi
      rcases Finset.mem_union.mp hm with hh|hh
      · obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hh
        obtain ⟨hi,hw,_⟩ := oddLabels_mem ha
        exact indexMore_first_triple h he hd w s hw (by simpa [oddBase] using hb) hi
      · obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hh
        obtain ⟨hi,hw,_⟩ := oddLabels_mem ha
        exact indexMore_third_triple h he hd w s hw (by simpa [oddBase] using hb) hi

theorem index_deep_prior (hz : 0 < (Numeric.z:ℝ)-(Numeric.b:ℝ))
    (hVU : (Numeric.v:ℝ) ≤ 7*(Numeric.u:ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ e : Charges n, legal e ∧
      0 < ∏ i, e i ∧
      (Numeric.prior:ℝ)+(Numeric.supplement:ℝ)+(Numeric.middleBonus:ℝ)+(Numeric.twoBonus:ℝ)+(Numeric.oddBonus:ℝ)+(Numeric.thirdBonus:ℝ)+(Numeric.sixTailBonus:ℝ)+(Numeric.eightTailBonus:ℝ)+(Numeric.endOneBonus:ℝ)+(Numeric.frontTwoBonus:ℝ)+(Numeric.wideBonus:ℝ)+(Numeric.sharedBonus:ℝ)+(Numeric.lateEightBonus:ℝ)+(Numeric.lateEightFarBonus:ℝ)+(Numeric.deepSixBonus:ℝ)+(Numeric.lastBonus:ℝ)-ε ≤
        Real.log (((∏ i, e i):ℕ):ℝ)/(2*(n:ℝ)^3*Real.log φ) := by
  filter_upwards [FibonacciMassCross.deep_prior_from_counts hz indexRankCutoff 274 hε]
    with n hN
  refine ⟨indexDeepCredit n,indexDeepCredit_legal n hVU,
    Finset.prod_pos (fun i _ => indexFourScopedCredit_pos n _ _ _ _ i),?_⟩
  rw [indexDeepCredit,indexFourScopedCredit_ratio]
  simp only [Finset.sum_add_distrib]
  apply hN (indexDeepAllCount n)
  intro d hd
  have hd' := (Finset.mem_Ioc.mp hd).1
  exact indexDeepAllCount_lower n d ((le_max_left _ _).trans_lt hd')

end FibFrame.Gates
