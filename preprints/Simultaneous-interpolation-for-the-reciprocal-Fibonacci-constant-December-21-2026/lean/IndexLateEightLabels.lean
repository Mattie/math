module

public import IndexLateEightCharge
public import IndexLateEightCount

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass
namespace FibFrame.Gates

theorem indexLateEightLabels_charged {p e d n : ℕ} (h : IndexRootParameters p e d)
    (he : e=(Nat.fib d).factorization p) (P : IndexPivotData) (hp : ¬p ∣ P.c.natAbs)
    (hd : 400 < d) (i : IndexCellNumber n) (a : IndexLabel) (ha : a∈indexLateEightLabels n d i) :
    IndexCharged (indexCells n) i p e d a := by
  obtain ⟨w,s⟩ := a
  obtain ⟨rfl,hw,hU,hG,hCap,hi⟩ := indexLateEightLabels_conditions ha
  exact indexLateEight_charge h he P hp hd w hw hU hG hCap hi

theorem indexLateEightLabels_not_old_phase {n d : ℕ} {i : IndexCellNumber n} {w : ℤ} {s : Bool}
    (ha : (w,s) ∈ indexLateEightLabels n d i) : ¬ indexPlusNegPhase w s := by
  obtain ⟨rfl,hw,_,_,_,_⟩ := indexLateEightLabels_conditions ha
  rintro ⟨_,h|h⟩
  · omega
  · cases h

end FibFrame.Gates
