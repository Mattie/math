module

public import IndexOriginNegative
public import IndexLiftCredit
public import IndexTwoCount

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciSpacing Filter
open scoped BigOperators goldenRatio
namespace FibFrame.Gates
def indexTwiceCredit (n : ℕ) : Charges n := indexLiftScopedCredit n (indexMiddleLabels n) (indexTwoLabels n)

theorem indexTwiceCredit_legal (n : ℕ) : legal (indexTwiceCredit n) :=
  by
    refine indexLiftScopedCredit_legal n _ _ (fun h hp hd => indexMiddleLabels_charged h indexPivotData hp hd)
      ?_ (indexTwoLabels_subset n) ?_ (fun _ => indexMiddleLabels_separated)
    · rintro p e d h hp hd i ⟨w,s⟩ hm
      obtain ⟨hi,hw,hl,hr,hc⟩ := indexTwoLabels_conditions hm
      exact indexOrigin_twice h indexPivotData hp hd w s hw hl hr hc hi
    · rintro d i ⟨⟨w,s⟩,hm⟩
      rw [(indexTwoLabels_conditions hm).1]
      rfl

theorem index_twice_prior {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ e : Charges n, legal e ∧
      0 < ∏ i, e i ∧
      (Numeric.prior:ℝ)+(Numeric.supplement:ℝ)+(Numeric.middleBonus:ℝ)+(Numeric.twoBonus:ℝ)-ε ≤
        Real.log (((∏ i, e i):ℕ):ℝ)/(2*(n:ℝ)^3*Real.log φ) := by
  filter_upwards [FibonacciMassCross.two_prior_from_counts indexRankCutoff 137 hε]
    with n hN
  refine ⟨indexTwiceCredit n,indexTwiceCredit_legal n,
    Finset.prod_pos (fun i _ => indexLiftScopedCredit_pos n _ _ i),?_⟩
  rw [indexTwiceCredit,indexLiftScopedCredit_ratio]
  simp only [Finset.sum_add_distrib]
  apply hN (indexTwoCount n)
  intro d hd
  have hd' := (Finset.mem_Ioc.mp hd).1
  exact indexTwoCount_lower n d ((le_max_left _ _).trans_lt hd')

end FibFrame.Gates
