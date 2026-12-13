module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

namespace LambertGap.Origin

noncomputable section

open scoped BigOperators

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Replace each selected row by the unit row at its chosen column. -/
def borderChoiceMatrix (M : Matrix ι ι R) (p : ι → Prop) [DecidablePred p]
    (choice : {i // p i} → ι) : Matrix ι ι R :=
  Matrix.of fun i j => if hi : p i then (if choice ⟨i, hi⟩ = j then 1 else 0) else M i j

-- A choice at an unselected row has exactly one value, which is ignored.
private def borderChoiceEquiv (p : ι → Prop) [DecidablePred p] :
    ({i // p i} → ι) ≃ ((i : ι) → {j : ι // ¬p i → j = i}) where
  toFun c i := if hi : p i then ⟨c ⟨i, hi⟩, fun hn => (hn hi).elim⟩ else ⟨i, fun _ => rfl⟩
  invFun c i := (c i.val).val
  left_inv c := by
    funext i
    simp [i.property]
  right_inv c := by
    funext i
    apply Subtype.ext
    by_cases hi : p i
    · simp [hi]
    · simpa [hi] using ((c i).property hi).symm

/-- Expand the selected rows of a determinant in the unit row basis. -/
theorem det_eq_sum_border_row_choices (M : Matrix ι ι R) (p : ι → Prop) [DecidablePred p] :
    M.det = ∑ choice : {i // p i} → ι,
      (∏ i : {i // p i}, M i (choice i)) * (borderChoiceMatrix M p choice).det := by
  let g (i : ι) (j : {j : ι // ¬p i → j = i}) : ι → R :=
    if p i then M i j.val • (fun k => if j.val = k then 1 else 0) else M i
  have hrow : M = fun i => ∑ j, g i j := by
    ext i k
    rw [Finset.sum_apply]
    by_cases hi : p i
    · simp only [g, hi, ite_true, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (⟨k, fun hn => (hn hi).elim⟩ : {j : ι // ¬p i → j = i})]
      · simp
      · intro j _ hne
        have hne' : j.val ≠ k := fun h => hne (Subtype.ext h)
        simp [hne']
      · simp
    · let : Unique {j : ι // ¬p i → j = i} :=
        ⟨⟨⟨i, fun _ => rfl⟩⟩, fun j => Subtype.ext (j.property hi)⟩
      simp [g, hi, Finset.univ_unique]
  let D : MultilinearMap R (fun _ : ι => ι → R) R := Matrix.detRowAlternating.toMultilinearMap
  change D M = _
  calc
    D M = D (fun i => ∑ j, g i j) := congrArg D hrow
    _ = ∑ r : ((i : ι) → {j : ι // ¬p i → j = i}), D (fun i => g i (r i)) := D.map_sum g
    _ = ∑ c : {i // p i} → ι, D (fun i => g i (borderChoiceEquiv p c i)) :=
      (Equiv.sum_comp (borderChoiceEquiv p) (fun r => D (fun i => g i (r i)))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro choice _
      let coeff (i : ι) : R := if hi : p i then M i (choice ⟨i, hi⟩) else 1
      have hcoeff : (∏ i, coeff i) = ∏ i : {i // p i}, M i (choice i) := by
        calc
          (∏ i, coeff i) = ∏ i ∈ Finset.univ.filter p, coeff i := by
            symm
            apply Finset.prod_subset (Finset.filter_subset _ _)
            intro i _ hi
            have hni : ¬p i := by simpa using hi
            simp [coeff, hni]
          _ = ∏ i : {i // p i}, coeff i := Finset.prod_subtype _ (by simp) _
          _ = ∏ i : {i // p i}, M i (choice i) := by
            apply Finset.prod_congr rfl
            intro i _
            simp [coeff, i.property]
      have hchoice (i : ι) : g i (borderChoiceEquiv p choice i) =
          coeff i • borderChoiceMatrix M p choice i := by
        funext k
        by_cases hi : p i <;> simp [g, coeff, borderChoiceMatrix, borderChoiceEquiv, hi]
      calc
        _ = D (fun i => coeff i • borderChoiceMatrix M p choice i) :=
          congrArg D (funext hchoice)
        _ = (∏ i, coeff i) * (borderChoiceMatrix M p choice).det :=
          D.map_smul_univ coeff (fun i => borderChoiceMatrix M p choice i)
        _ = _ := by rw [hcoeff]

/-- Membership of each selected-row expansion term implies membership of the determinant. -/
theorem det_mem_of_border_row_choices (S : AddSubmonoid R) (M : Matrix ι ι R)
    (p : ι → Prop) [DecidablePred p]
    (h : ∀ choice : {i // p i} → ι,
      (∏ i : {i // p i}, M i (choice i)) * (borderChoiceMatrix M p choice).det ∈ S) :
    M.det ∈ S := by
  rw [det_eq_sum_border_row_choices M p]
  exact S.sum_mem fun choice _ => h choice

/-- A repeated choice gives two equal unit rows. -/
theorem det_borderChoiceMatrix_eq_zero_of_not_injective (M : Matrix ι ι R)
    (p : ι → Prop) [DecidablePred p] (choice : {i // p i} → ι)
    (h : ¬Function.Injective choice) : (borderChoiceMatrix M p choice).det = 0 := by
  rw [Function.Injective] at h
  push Not at h
  obtain ⟨i, j, hij, hne⟩ := h
  apply Matrix.det_zero_of_row_eq (show i.val ≠ j.val from fun he => hne (Subtype.ext he))
  funext k
  simp [borderChoiceMatrix, i.property, j.property, hij]

/-- Once the chosen columns have been aligned with their rows, the unit rows
can be removed along with those columns. -/
theorem det_borderChoiceMatrix_permute_eq_compl (M : Matrix ι ι R)
    (p : ι → Prop) [DecidablePred p] (choice : {i // p i} → ι)
    (σ : Equiv.Perm ι) (hσ : ∀ i : {i // p i}, σ i.val = choice i) :
    ((borderChoiceMatrix M p choice).submatrix id σ).det =
      (M.submatrix (Subtype.val : {i // ¬p i} → ι) (fun j : {i // ¬p i} => σ j.val)).det := by
  let A := (borderChoiceMatrix M p choice).submatrix id σ
  let r := Equiv.sumCompl p
  let C := M.submatrix (Subtype.val : {i // ¬p i} → ι) (fun j : {i // p i} => σ j.val)
  let D := M.submatrix (Subtype.val : {i // ¬p i} → ι) (fun j : {i // ¬p i} => σ j.val)
  have hunit (i j : ι) (hi : p i) : A i j = if i = j then 1 else 0 := by
    simp [A, borderChoiceMatrix, hi, ← hσ ⟨i, hi⟩, σ.injective.eq_iff]
  have hfree (i j : ι) (hi : ¬p i) : A i j = M i (σ j) := by
    simp [A, borderChoiceMatrix, hi]
  have hA : A.submatrix r r = Matrix.fromBlocks (1 : Matrix {i // p i} {i // p i} R) 0 C D := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [r, hunit _ _ i.property, Matrix.one_apply, Subtype.ext_iff]
    · have hne : i.val ≠ j.val := fun h => j.property (h ▸ i.property)
      simp [r, hunit _ _ i.property, hne]
    · simp [r, hfree _ _ i.property, C]
    · simp [r, hfree _ _ i.property, D]
  change A.det = D.det
  rw [← Matrix.det_submatrix_equiv_self r A, hA, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, one_mul]

end

end LambertGap.Origin
