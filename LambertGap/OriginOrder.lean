module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.LaurentSeries

@[expose] public section

namespace LambertGap.Origin

noncomputable section

open scoped BigOperators

/-- Laurent series of order at least the given integer form an additive submonoid. -/
def orderAtLeast (K : Type*) [Field K] (N : ℤ) : AddSubmonoid (LaurentSeries K) where
  carrier := {x | (N : WithTop ℤ) ≤ x.orderTop}
  zero_mem' := by
    change (N : WithTop ℤ) ≤ (0 : LaurentSeries K).orderTop
    rw [HahnSeries.orderTop_zero]
    exact le_top
  add_mem' := by
    intro a b ha hb
    change (N : WithTop ℤ) ≤ a.orderTop at ha
    change (N : WithTop ℤ) ≤ b.orderTop at hb
    change (N : WithTop ℤ) ≤ (a + b).orderTop
    exact (le_min ha hb).trans HahnSeries.min_orderTop_le_orderTop_add

variable {ι K : Type*} [Field K]

@[simp]
theorem mem_orderAtLeast {N : ℤ} {x : LaurentSeries K} :
    x ∈ orderAtLeast K N ↔ (N : WithTop ℤ) ≤ x.orderTop := Iff.rfl

@[simp]
theorem orderTop_integer_sign (u : ℤˣ) : (((u : ℤ) : LaurentSeries K)).orderTop = 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [HahnSeries.orderTop_one]

@[simp]
theorem orderTop_mul_integer_sign (u : ℤˣ) (x : LaurentSeries K) :
    (((u : ℤ) : LaurentSeries K) * x).orderTop = x.orderTop := by
  rw [HahnSeries.orderTop_mul, orderTop_integer_sign, zero_add]

private theorem le_orderTop_prod (s : Finset ι) (x : ι → LaurentSeries K) (w : ι → ℤ)
    (h : ∀ i ∈ s, (w i : WithTop ℤ) ≤ (x i).orderTop) :
    ((∑ i ∈ s, w i : ℤ) : WithTop ℤ) ≤ (∏ i ∈ s, x i).orderTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HahnSeries.orderTop_one]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, WithTop.coe_add, HahnSeries.orderTop_mul]
    exact add_le_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Entrywise order bounds give a determinant order bound if every permutation
has enough total cost. -/
theorem orderTop_det_ge_of_permCosts [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (LaurentSeries K)) (w : ι → ι → ℤ) (N : ℤ)
    (hw : ∀ i j, (w i j : WithTop ℤ) ≤ (M i j).orderTop)
    (hcost : ∀ σ : Equiv.Perm ι, N ≤ ∑ j, w (σ j) j) :
    (N : WithTop ℤ) ≤ M.det.orderTop := by
  change M.det ∈ orderAtLeast K N
  rw [Matrix.det_apply']
  apply (orderAtLeast K N).sum_mem
  intro σ _
  rw [mem_orderAtLeast, orderTop_mul_integer_sign]
  exact (WithTop.coe_le_coe.mpr (hcost σ)).trans
    (le_orderTop_prod Finset.univ (fun j => M (σ j) j) (fun j => w (σ j) j)
      (fun j _ => hw (σ j) j))

end

end LambertGap.Origin
