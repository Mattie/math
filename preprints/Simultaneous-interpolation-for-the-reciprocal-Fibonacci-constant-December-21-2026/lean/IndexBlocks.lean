module

public import IndexFiltration

@[expose] public section

namespace FibonacciSpacing

open scoped BigOperators

variable {n : ℕ} {A : Fin n → Type*} [∀ i, AddCommGroup (A i)]

/-- Ambient subgroup with the first k output blocks equal to zero. -/
def prefixZero (k : ℕ) : AddSubgroup ((i : Fin n) → A i) where
  carrier := {x | ∀ i : Fin n, (i : ℕ) < k → x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i hi
    change x i + y i = 0
    rw [hx i hi, hy i hi, add_zero]
  neg_mem' := by
    intro x hx i hi
    change -x i = 0
    rw [hx i hi, neg_zero]

theorem prefixZero_step (k : ℕ) : prefixZero (A := A) (k + 1) ≤ prefixZero k :=
  fun _ hx i hi => hx i (Nat.lt_succ_of_lt hi)

/-- The next block projection on the previous ambient kernel. -/
def prefixProjection (i : Fin n) : prefixZero (A := A) i →+ A i where
  toFun x := x.val i
  map_zero' := rfl
  map_add' _ _ := rfl

theorem prefixProjection_surjective (i : Fin n) :
    Function.Surjective (prefixProjection (A := A) i) := by
  intro y
  classical
  let x : (j : Fin n) → A j := Function.update 0 i y
  have hx : x ∈ prefixZero (A := A) i := by
    intro j hj
    have hji : j ≠ i := fun h => Nat.lt_irrefl _ (h ▸ hj)
    simp [x, Function.update_of_ne hji]
  exact ⟨⟨x, hx⟩, Function.update_self i y 0⟩

theorem prefixProjection_ker (i : Fin n) :
    (prefixProjection (A := A) i).ker =
      (prefixZero ((i : ℕ) + 1)).comap (prefixZero i).subtype := by
  ext x
  change x.val i = 0 ↔ ∀ j : Fin n, (j : ℕ) < (i : ℕ) + 1 → x.val j = 0
  constructor
  · intro hi j hj
    by_cases hij : j = i
    · rwa [hij]
    · apply x.property
      exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) (fun h => hij (Fin.ext h))
  · exact fun h => h i (Nat.lt_succ_self _)

/-- The full joint index is divisible by the product of indices of any
containment lattices for the successive coordinate images. -/
theorem index_blocks_dvd (L : AddSubgroup ((i : Fin n) → A i))
    (m : Fin n → ℕ)
    (h : ∀ i, m i ∣ ((L.comap (prefixZero i).subtype).map
      (prefixProjection i)).index) :
    (∏ i, m i) ∣ L.index := by
  have h0 : prefixZero (A := A) 0 = ⊤ := by
    ext x
    exact iff_of_true (fun i hi => (Nat.not_lt_zero i hi).elim) trivial
  have hn : prefixZero (A := A) n = ⊥ := by
    ext x
    change (∀ i : Fin n, (i : ℕ) < n → x i = 0) ↔ x = 0
    exact ⟨fun hx => funext (fun i => hx i i.isLt), by rintro rfl; exact fun _ _ => rfl⟩
  have hs (i : Fin n) :
      ((L ⊓ prefixZero i) ⊔ prefixZero ((i : ℕ) + 1)).relIndex (prefixZero i) =
      ((L.comap (prefixZero i).subtype).map (prefixProjection i)).index := by
    rw [← index_filtration_step _ _ _ (prefixZero_step i)]
    exact index_filtration_step_image _ _ _ (prefixZero_step i) _
      (prefixProjection_surjective i) (prefixProjection_ker i)
  rw [index_filtration L prefixZero prefixZero_step h0 n hn, ← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => (hs i).symm ▸ h i

end FibonacciSpacing
