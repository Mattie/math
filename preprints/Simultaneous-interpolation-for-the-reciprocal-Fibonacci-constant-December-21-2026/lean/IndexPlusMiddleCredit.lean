module

public import IndexPlusMiddleCount

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciSpacing Filter
open scoped BigOperators goldenRatio
namespace FibFrame.Gates
def indexMiddleCredit (n : ℕ) : Charges n := indexScopedCredit n (indexMiddleLabels n)

theorem indexMiddleCredit_legal (n : ℕ) : legal (indexMiddleCredit n) :=
  indexScopedCredit_legal n _ (fun h hp hd => indexMiddleLabels_charged h indexPivotData hp hd)
    (fun _ => indexMiddleLabels_separated)

theorem index_middle_prior {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ e : Charges n, legal e ∧
      0 < ∏ i, e i ∧
      (Numeric.prior:ℝ)+(Numeric.supplement:ℝ)+(Numeric.middleBonus:ℝ)-ε ≤
        Real.log (((∏ i, e i):ℕ):ℝ)/(2*(n:ℝ)^3*Real.log φ) := by
  filter_upwards [FibonacciMassCross.middle_prior_from_counts indexRankCutoff 129 hε]
    with n hN
  refine ⟨indexMiddleCredit n,indexMiddleCredit_legal n,
    Finset.prod_pos (fun i _ => indexScopedCredit_pos n _ i),?_⟩
  rw [indexMiddleCredit,indexScopedCredit_ratio]
  apply hN (indexMiddleCount n)
  intro d hd
  have hd' := (Finset.mem_Ioc.mp hd).1
  exact indexMiddleCount_lower n d (by omega)

end FibFrame.Gates
