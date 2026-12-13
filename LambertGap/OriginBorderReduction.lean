module

public import LambertGap.OriginBorderRows
public import LambertGap.OriginOrder

@[expose] public section

namespace LambertGap.Origin

open scoped BigOperators

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- Add the order bounds on the selected row entries and their complementary
minor to bound the order of the full determinant. -/
theorem orderTop_det_ge_of_borderReduction (M : Matrix ι ι (LaurentSeries K))
    (p : ι → Prop) [DecidablePred p] (B N : ℤ)
    (hBorder : ∀ choice : {i // p i} → ι, Function.Injective choice →
      (∀ i : {i // p i}, M i (choice i) ≠ 0) →
      (B : WithTop ℤ) ≤ (∏ i : {i // p i}, M i (choice i)).orderTop)
    (hResidual : ∀ choice : {i // p i} → ι, Function.Injective choice →
      (∀ i : {i // p i}, M i (choice i) ≠ 0) → ∀ σ : Equiv.Perm ι,
      (∀ i : {i // p i}, σ i.val = choice i) →
      (N : WithTop ℤ) ≤
        (M.submatrix (Subtype.val : {i // ¬p i} → ι) (fun j : {i // ¬p i} => σ j.val)).det.orderTop) :
    ((B + N : ℤ) : WithTop ℤ) ≤ M.det.orderTop := by
  classical
  apply mem_orderAtLeast.mp
  apply det_mem_of_border_row_choices (orderAtLeast K (B + N)) M p
  intro choice
  by_cases hinj : Function.Injective choice
  · by_cases hnz : ∀ i : {i // p i}, M i (choice i) ≠ 0
    · obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair Subtype.val choice Subtype.val_injective hinj
      have hdet := congrArg (fun x : LaurentSeries K => x.orderTop)
        (det_borderChoiceMatrix_permute_eq_compl M p choice σ hσ)
      rw [Matrix.det_permute', orderTop_mul_integer_sign] at hdet
      rw [mem_orderAtLeast, WithTop.coe_add, HahnSeries.orderTop_mul, hdet]
      exact add_le_add (hBorder choice hinj hnz) (hResidual choice hinj hnz σ hσ)
    · push Not at hnz
      obtain ⟨i, hi⟩ := hnz
      have hprod : (∏ j : {i // p i}, M j (choice j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hi
      rw [hprod, zero_mul]
      exact (orderAtLeast K (B + N)).zero_mem
  · rw [det_borderChoiceMatrix_eq_zero_of_not_injective M p choice hinj, mul_zero]
    exact (orderAtLeast K (B + N)).zero_mem

end LambertGap.Origin
