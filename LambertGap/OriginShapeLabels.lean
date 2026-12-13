module

public import LambertGap.LocalShapes
public import LambertGap.OriginBorderShape
public import Mathlib.Data.Fin.Rev
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-! Decompositions of the two matrix shapes into negative and nonnegative labels. -/

namespace LambertGap.Origin

open RootLocal (unequalSize unequalRow unequalCol)

/-- The negative border is enumerated from `-1` downwards in the first summand.
The second summand preserves the order of the nonnegative indices. -/
def borderFinEquiv {m p N : ℕ} (hsize : m + p = N) : Fin m ⊕ Fin p ≃ Fin N :=
  ((Equiv.sumCongr Fin.revPerm (Equiv.refl _)).trans finSumFinEquiv).trans (finCongr hsize)

@[simp] theorem borderFinEquiv_inl_val {m p N : ℕ} (hsize : m + p = N) (i : Fin m) :
    (borderFinEquiv hsize (.inl i)).val = m - (i.val + 1) := rfl

@[simp] theorem borderFinEquiv_inr_val {m p N : ℕ} (hsize : m + p = N) (i : Fin p) :
    (borderFinEquiv hsize (.inr i)).val = m + i.val := rfl

/-- The row and column decomposition of the fixed-gap matrix. -/
def fixedGapEquiv (n : ℕ) :
    Fin (borderWidth n) ⊕ Fin (height n + borderWidth n) ≃ Fin (matrixSize n) :=
  borderFinEquiv (by unfold matrixSize; omega)

/-- The row decomposition of the unequal-border matrix. -/
def unequalRowEquiv (n : ℕ) : Fin (9 * n) ⊕ Fin (160 * n + 8 * n) ≃ Fin (unequalSize n) :=
  borderFinEquiv (by unfold unequalSize; omega)

/-- The column decomposition of the unequal-border matrix. -/
def unequalColEquiv (n : ℕ) : Fin (8 * n) ⊕ Fin (160 * n + 9 * n) ≃ Fin (unequalSize n) :=
  borderFinEquiv (by unfold unequalSize; omega)

/-- The nonnegative labels of the fixed-gap matrix on either axis. -/
def fixedGapLabels (n : ℕ) (i : Fin (height n + borderWidth n)) : ℕ :=
  i.val + if i.val < n then 0 else 16 * n

/-- The nonnegative row labels of the unequal-border matrix. -/
def unequalRowLabels (n : ℕ) (i : Fin (160 * n + 8 * n)) : ℕ := i.val + 3 * n

/-- The nonnegative column labels of the unequal-border matrix. -/
def unequalColLabels (n : ℕ) (i : Fin (160 * n + 9 * n)) : ℕ := i.val + 5 * n

theorem fixedGapLabels_mono (n : ℕ) : Monotone (fixedGapLabels n) := by
  intro i j hij
  have hval : i.val ≤ j.val := hij
  unfold fixedGapLabels
  split <;> split <;> omega

theorem unequalRowLabels_mono (n : ℕ) : Monotone (unequalRowLabels n) := by
  intro i j hij
  exact Nat.add_le_add_right hij _

theorem unequalColLabels_mono (n : ℕ) : Monotone (unequalColLabels n) := by
  intro i j hij
  exact Nat.add_le_add_right hij _

theorem fixedGapLabels_le (n : ℕ) (i : Fin (height n + borderWidth n)) :
    fixedGapLabels n i ≤ 1086 * n - 1 := by
  have hi := i.isLt
  unfold height borderWidth at hi
  unfold fixedGapLabels
  split <;> omega

theorem unequalRowLabels_le (n : ℕ) (i : Fin (160 * n + 8 * n)) :
    unequalRowLabels n i ≤ 171 * n - 1 := by
  have hi := i.isLt
  unfold unequalRowLabels
  omega

theorem unequalColLabels_le (n : ℕ) (i : Fin (160 * n + 9 * n)) :
    unequalColLabels n i ≤ 174 * n - 1 := by
  have hi := i.isLt
  unfold unequalColLabels
  omega

theorem fixedGapEquiv_labels (n : ℕ) (i : Fin (borderWidth n) ⊕ Fin (height n + borderWidth n)) :
    LambertGap.selectedIndex n (fixedGapEquiv n i) =
      i.elim (fun j => -((j.val + 1 : ℕ) : ℤ)) (fun j => (fixedGapLabels n j : ℤ)) := by
  cases i with
  | inl j =>
    have hj := j.isLt
    have hlt : (fixedGapEquiv n (.inl j)).val < borderWidth n := by
      rw [fixedGapEquiv, borderFinEquiv_inl_val]
      omega
    rw [LambertGap.selectedIndex, ite_eq_left hlt]
    simp only [fixedGapEquiv, borderFinEquiv_inl_val, Sum.elim_inl]
    omega
  | inr j =>
    have hnlt : ¬ (fixedGapEquiv n (.inr j)).val < borderWidth n := by
      rw [fixedGapEquiv, borderFinEquiv_inr_val]
      omega
    rw [LambertGap.selectedIndex, ite_eq_right hnlt]
    simp [fixedGapEquiv, fixedGapLabels]

private theorem shiftedLabels_on_borderFinEquiv {m p N : ℕ} (hsize : m + p = N)
    (shift : ℕ) (i : Fin m ⊕ Fin p) :
    ((borderFinEquiv hsize i).val : ℤ) - (m : ℤ) +
        (if (borderFinEquiv hsize i).val < m then 0 else (shift : ℤ)) =
      i.elim (fun j => -((j.val + 1 : ℕ) : ℤ)) (fun j => ((j.val + shift : ℕ) : ℤ)) := by
  cases i with
  | inl j =>
    have hj := j.isLt
    have hlt : (borderFinEquiv hsize (.inl j)).val < m := by
      rw [borderFinEquiv_inl_val]
      omega
    rw [ite_eq_left hlt]
    simp only [borderFinEquiv_inl_val, Sum.elim_inl]
    omega
  | inr j =>
    have hnlt : ¬ (borderFinEquiv hsize (.inr j)).val < m := by
      rw [borderFinEquiv_inr_val]
      omega
    rw [ite_eq_right hnlt]
    simp only [borderFinEquiv_inr_val, Sum.elim_inr]
    omega

theorem unequalRowEquiv_labels (n : ℕ) (i : Fin (9 * n) ⊕ Fin (160 * n + 8 * n)) :
    unequalRow n (unequalRowEquiv n i) =
      i.elim (fun j => -((j.val + 1 : ℕ) : ℤ)) (fun j => (unequalRowLabels n j : ℤ)) :=
  shiftedLabels_on_borderFinEquiv _ (3 * n) i

theorem unequalColEquiv_labels (n : ℕ) (i : Fin (8 * n) ⊕ Fin (160 * n + 9 * n)) :
    unequalCol n (unequalColEquiv n i) =
      i.elim (fun j => -((j.val + 1 : ℕ) : ℤ)) (fun j => (unequalColLabels n j : ℤ)) :=
  shiftedLabels_on_borderFinEquiv _ (5 * n) i

@[simp] theorem signedLabels_fixedGap (n : ℕ) :
    signedLabels (fixedGapEquiv n) (fixedGapLabels n) = LambertGap.selectedIndex n := by
  funext i
  simpa only [signedLabels, Equiv.apply_symm_apply] using
    (fixedGapEquiv_labels n ((fixedGapEquiv n).symm i)).symm

@[simp] theorem signedLabels_unequalRow (n : ℕ) :
    signedLabels (unequalRowEquiv n) (unequalRowLabels n) = unequalRow n := by
  funext i
  simpa only [signedLabels, Equiv.apply_symm_apply] using
    (unequalRowEquiv_labels n ((unequalRowEquiv n).symm i)).symm

@[simp] theorem signedLabels_unequalCol (n : ℕ) :
    signedLabels (unequalColEquiv n) (unequalColLabels n) = unequalCol n := by
  funext i
  simpa only [signedLabels, Equiv.apply_symm_apply] using
    (unequalColEquiv_labels n ((unequalColEquiv n).symm i)).symm

end LambertGap.Origin
