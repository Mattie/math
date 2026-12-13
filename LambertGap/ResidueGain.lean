module

public import LambertGap.PoleSaving
public import LambertGap.CollisionCount
public import Mathlib.Data.Finset.Prod

@[expose] public section

/-! Residue-class pair counting and finite two-family determinant saving. -/

namespace LambertGap
open scoped BigOperators
open Polynomial

/-- Equal-class ordered pairs count as two-element subsets within each fiber. -/
theorem pair_gain_eq_sum_choose {α κ : Type*} [Fintype α] [LinearOrder α] [LocallyFiniteOrderTop α]
    [Fintype κ] [DecidableEq κ] (f : α → κ) :
    (∑ i : α, ∑ j ∈ Finset.Ioi i, if f i = f j then 1 else 0) =
      ∑ r : κ, (Finset.univ.filter (fun i => f i = r)).card.choose 2 := by
  classical
  let pairs := (Finset.univ : Finset (α × α)).filter
    (fun x => x.1 < x.2 ∧ f x.1 = f x.2)
  have hp : (∑ i : α, ∑ j ∈ Finset.Ioi i, if f i = f j then 1 else 0) =
      pairs.card := by
    simp only [pairs, Finset.card_eq_sum_ones, Finset.sum_filter,
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_filter]
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp
  rw [hp]
  have hf := Finset.card_eq_sum_card_fiberwise
    (s := pairs) (t := (Finset.univ : Finset κ))
    (f := fun x : α × α => f x.1) (by intro x _; exact Finset.mem_univ _)
  rw [hf]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Finset.card_product_filter_lt]
  congr 1
  ext x
  simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_product]
  aesop

/-- Fiber cardinality is unchanged by enumerating a subset. -/
theorem enum_fiber_card {α ι κ : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    [DecidableEq κ] (P : ι → Prop) [DecidablePred P] (f : ι → κ) (r : κ)
    (e : α ≃ {i // P i}) :
    (Finset.univ.filter (fun i : α => f (e i) = r)).card =
      (Finset.univ.filter (fun i => P i ∧ f i = r)).card := by
  classical
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  apply Fintype.card_congr
  exact (e.subtypeEquiv (fun _ => Iff.rfl)).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter P (fun i => f i = r))

/-- Convert the enumerated pair gain to the two class counts in each partition. -/
theorem rowPartitionGain_eq_sum_choose {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f : ι → κ) (s : Finset ι) :
    rowPartitionGain (fun i j => if f i = f j then 1 else 0) s =
      ∑ r : κ, ((Finset.univ.filter (fun i => i ∈ s ∧ f i = r)).card.choose 2 +
        (Finset.univ.filter (fun i => i ∉ s ∧ f i = r)).card.choose 2) := by
  classical
  unfold rowPartitionGain
  rw [pair_gain_eq_sum_choose, pair_gain_eq_sum_choose, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  simp only [rowPartitionEquiv, Equiv.trans_apply, Equiv.sumCongr_apply,
    Sum.map_inl, Sum.map_inr, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
  rw [enum_fiber_card (fun i => i ∈ s) f r,
    enum_fiber_card (fun i => i ∉ s) f r]

/-- A balanced-split lower bound applies uniformly to every row partition. -/
theorem sum_fiber_bound_le_rowPartitionGain {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f : ι → κ) (B : ℕ → ℕ)
    (hB : ∀ a b, B (a + b) ≤ a.choose 2 + b.choose 2) (s : Finset ι) :
    (∑ r : κ, B (Finset.univ.filter (fun i => f i = r)).card) ≤
      rowPartitionGain (fun i j => if f i = f j then 1 else 0) s := by
  classical
  rw [rowPartitionGain_eq_sum_choose]
  apply Finset.sum_le_sum
  intro r _
  have hc : (Finset.univ.filter (fun i => i ∈ s ∧ f i = r)).card +
      (Finset.univ.filter (fun i => i ∉ s ∧ f i = r)).card =
      (Finset.univ.filter (fun i => f i = r)).card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun i => f i = r)) (fun i => i ∈ s)
    simpa only [Finset.filter_filter, and_comm] using h
  rw [← hc]
  exact hB _ _

/-- The complete finite two-family determinant bound from class collisions.
The function `B` may be instantiated by the balanced collision count. -/
theorem pow_sum_fiber_bound_dvd_det_two_families
    {R ι κ : Type*} [CommRing R] [Nontrivial R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f : ι → κ) (B : ℕ → ℕ)
    (hB : ∀ a b, B (a + b) ≤ a.choose 2 + b.choose 2)
    (v : ι → R) (p q : ι → R[X]) (scaleA scaleB : ι → R)
    (d : R) (hcollision : ∀ i j, f i = f j → d ∣ v j - v i) :
    d ^ (∑ r : κ, B (Finset.univ.filter (fun i => f i = r)).card) ∣
      Matrix.det (fun i j => scaleA i * (p j).eval (v i) +
        scaleB i * (q j).eval (v i)) := by
  apply pow_dvd_det_two_polynomial_families v p q scaleA scaleB d
    (fun i j => if f i = f j then 1 else 0)
  · intro i j
    split_ifs with h
    · simpa only [pow_one] using hcollision i j h
    · simp
  · exact sum_fiber_bound_le_rowPartitionGain f B hB

/-- The balanced collision count is a uniform divisor exponent for the actual
two-family determinant. -/
theorem pow_balanced_fibers_dvd_det_two_families
    {R ι κ : Type*} [CommRing R] [Nontrivial R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f : ι → κ) (v : ι → R) (p q : ι → R[X]) (scaleA scaleB : ι → R)
    (d : R) (hcollision : ∀ i j, f i = f j → d ∣ v j - v i) :
    d ^ (∑ r : κ, balancedPairs (Finset.univ.filter (fun i => f i = r)).card) ∣
      Matrix.det (fun i j => scaleA i * (p j).eval (v i) +
        scaleB i * (q j).eval (v i)) :=
  pow_sum_fiber_bound_dvd_det_two_families f balancedPairs balancedPairs_le
    v p q scaleA scaleB d hcollision

/-- Residue labels for all selected rows, including the negative border. -/
def selectedResidue (n e : ℕ) (he : 0 < e) (i : Fin (matrixSize n)) : Fin e :=
  ⟨(selectedIndex n i % (e : ℤ)).toNat, by
    have h := Int.emod_lt_of_pos (selectedIndex n i) (by omega : (0 : ℤ) < e)
    omega⟩

theorem selectedResidue_eq_iff (n e : ℕ) (he : 0 < e)
    (i : Fin (matrixSize n)) (r : Fin e) :
    selectedResidue n e he i = r ↔ selectedIndex n i % (e : ℤ) = (r : ℤ) := by
  have hn := Int.emod_nonneg (selectedIndex n i) (by omega : (e : ℤ) ≠ 0)
  simp only [Fin.ext_iff, selectedResidue]
  omega

/-- The exact residue-count sum used by the signed clearer is a divisor exponent
for two polynomial families evaluated at the selected rows. -/
theorem pow_selected_collision_count_dvd_det_two_families
    {R : Type*} [CommRing R] [Nontrivial R] (n e : ℕ) (he : 0 < e)
    (v : Fin (matrixSize n) → R) (p q : Fin (matrixSize n) → R[X])
    (scaleA scaleB : Fin (matrixSize n) → R) (d : R)
    (hcollision : ∀ i j, selectedIndex n i % (e : ℤ) = selectedIndex n j % (e : ℤ) →
      d ∣ v j - v i) :
    d ^ (∑ r ∈ Finset.range e, balancedPairs (residueClassSize n e r)) ∣
      Matrix.det (fun i j => scaleA i * (p j).eval (v i) +
        scaleB i * (q j).eval (v i)) := by
  have hc : ∀ i j, selectedResidue n e he i = selectedResidue n e he j →
      d ∣ v j - v i := by
    intro i j hij
    apply hcollision
    have hi := (selectedResidue_eq_iff n e he i (selectedResidue n e he j)).mp hij
    have hj := (selectedResidue_eq_iff n e he j (selectedResidue n e he j)).mp rfl
    exact hi.trans hj.symm
  have h := pow_balanced_fibers_dvd_det_two_families
    (selectedResidue n e he) v p q scaleA scaleB d hc
  have hcount : (∑ r : Fin e, balancedPairs
      (Finset.univ.filter (fun i => selectedResidue n e he i = r)).card) =
      ∑ r ∈ Finset.range e, balancedPairs (residueClassSize n e r) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro r _
    simp only [selectedResidue_eq_iff, residueClassSize]
  rwa [hcount] at h

end LambertGap
