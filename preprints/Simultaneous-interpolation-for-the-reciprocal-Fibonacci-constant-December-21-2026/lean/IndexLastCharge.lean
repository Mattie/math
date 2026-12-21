module

public import IndexDeepCharge
public import IndexLastLabelsCount

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing
namespace FibFrame.Gates

variable {p e d n : ℕ}

theorem indexLast_second (h : IndexRootParameters p e d) (he : e = (Nat.fib d).factorization p)
    (hp : ¬p ∣ indexPivotData.c.natAbs) (hd : 400 < d)
    (i : IndexCellNumber n) (a : IndexLabel) (ha : a ∈ indexLastSecondLabels n d i) :
    IndexEndDoubleCharged (indexCells n) i p e d a := by
  obtain ⟨w,s⟩ := a
  obtain ⟨hi,hw,rfl,hLo,_⟩ := indexLastSecondLabels_conditions ha
  have H := indexDeep_end h he indexPivotData hp hd w true true false (by omega)
    (by simp) hLo (by simp) (by simp) hi (2*e) (by omega)
    (by norm_num [indexDeepBill]; omega)
  intro x hx hg A Y hA hY
  exact H x hx hg A Y hA hY

theorem indexLast_third (h : IndexRootParameters p e d) (he : e = (Nat.fib d).factorization p)
    (hp : ¬p ∣ indexPivotData.c.natAbs) (hd : 400 < d)
    (hVU : (Numeric.v:ℝ) ≤ 7*(Numeric.u:ℝ))
    (i : IndexCellNumber n) (a : IndexLabel) (ha : a ∈ indexLastThirdLabels n d i) :
    IndexTripleCharged (indexCells n) i p e d a := by
  obtain ⟨w,s⟩ := a
  obtain ⟨hi,hw,hAbs,hHi,_,hCap⟩ := indexLastThirdLabels_conditions hVU ha
  exact indexDeep_end h he indexPivotData hp hd w s false false hw
    (by simp) (by omega) (fun _ => hHi) (fun _ => ⟨hAbs,hCap⟩) hi (3*e) (by omega)
    (by norm_num [indexDeepBill]; omega)

theorem indexLast_fourth (h : IndexRootParameters p e d) (he : e = (Nat.fib d).factorization p)
    (hp : ¬p ∣ indexPivotData.c.natAbs) (hd : 400 < d)
    (hVU : (Numeric.v:ℝ) ≤ 7*(Numeric.u:ℝ))
    (i : IndexCellNumber n) (a : IndexLabel) (ha : a ∈ indexLastFourthLabels n d i) :
    IndexFourthCharged (indexCells n) i p e d a := by
  obtain ⟨w,s⟩ := a
  obtain ⟨hi,hw,hAbs,hHi,hT,hCap⟩ := indexLastFourthLabels_conditions hVU ha
  exact indexDeep_end h he indexPivotData hp hd w s false true hw
    (fun _ => hT) (by omega) (fun _ => hHi) (fun _ => ⟨hAbs,hCap⟩) hi (4*e) (by omega)
    (by norm_num [indexDeepBill]; omega)

end FibFrame.Gates
