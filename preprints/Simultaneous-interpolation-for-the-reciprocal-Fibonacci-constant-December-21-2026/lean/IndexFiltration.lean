module

public import Index
public import Mathlib.Algebra.Group.Subgroup.Order

@[expose] public section

namespace FibonacciSpacing

variable {G : Type*} [AddCommGroup G]

/-- One factor in the ambient filtration can be computed by restricting the
image to the previous zero outputs. -/
theorem index_filtration_step (L K K' : AddSubgroup G) (hle : K' ≤ K) :
    (L ⊔ K').relIndex (L ⊔ K) = ((L ⊓ K) ⊔ K').relIndex K := by
  calc
    (L ⊔ K').relIndex (L ⊔ K) = (L ⊔ K').relIndex K := by
      rw [← AddSubgroup.relIndex_sup_right K (L ⊔ K'), sup_comm K (L ⊔ K'),
        sup_assoc, sup_eq_right.mpr hle]
    _ = ((L ⊓ K) ⊔ K').relIndex K := by
      rw [← AddSubgroup.inf_relIndex_right,
        sup_comm L K', sup_inf_assoc_of_le L hle, sup_comm]

open scoped BigOperators

/-- A decreasing chain of zero-output subgroups computes the joint index
as the product of the relative indices of successive images. -/
theorem index_filtration (L : AddSubgroup G) (K : ℕ → AddSubgroup G)
    (hk : ∀ i, K (i + 1) ≤ K i) (h0 : K 0 = ⊤) (n : ℕ) (hn : K n = ⊥) :
    L.index = ∏ i ∈ Finset.range n, ((L ⊓ K i) ⊔ K (i + 1)).relIndex (K i) := by
  have h (m : ℕ) :
      (L ⊔ K m).index = ∏ i ∈ Finset.range m, ((L ⊓ K i) ⊔ K (i + 1)).relIndex (K i) := by
    induction m with
    | zero => simp [h0]
    | succ m ih =>
      rw [Finset.prod_range_succ, ← index_filtration_step _ _ _ (hk m), ← ih, mul_comm]
      exact (AddSubgroup.relIndex_mul_index (sup_le_sup_left (hk m) _)).symm
  simpa [hn] using h n


/-- Convert a step of the filtration to the index in its output coordinates.
The map on the current ambient kernel must be onto. -/
theorem index_filtration_step_image {H : Type*} [AddCommGroup H]
    (L K K' : AddSubgroup G) (hle : K' ≤ K)
    (q : K →+ H) (hs : Function.Surjective q)
    (hker : q.ker = K'.comap K.subtype) :
    (L ⊔ K').relIndex (L ⊔ K) = ((L.comap K.subtype).map q).index := by
  have hr : K.subtype.range = K := AddSubgroup.range_subtype _
  have h₁ : L ⊓ K ≤ K.subtype.range := hr.symm ▸ inf_le_right
  have h₂ : K' ≤ K.subtype.range := hr.symm ▸ hle
  have hK : K.comap K.subtype = ⊤ := by
    ext x
    exact iff_of_true x.property trivial
  have hsup : ((L ⊓ K) ⊔ K').comap K.subtype =
      L.comap K.subtype ⊔ K'.comap K.subtype := by
    rw [← AddSubgroup.comap_sup_eq_of_le_range _ h₁ h₂,
      AddSubgroup.comap_inf, hK, inf_top_eq]
  rw [index_filtration_step _ _ _ hle]
  change (((L ⊓ K) ⊔ K').comap K.subtype).index = _
  rw [hsup, ← hker, AddSubgroup.index_map, AddMonoidHom.range_eq_top.mpr hs,
    AddSubgroup.index_top, mul_one]
/-- The step index is a multiple of any known divisibility bound on the
successive image, even when no basis for the image itself is specified. -/
theorem index_step_dvd {H : Type*} [AddCommGroup H]
    (L K K' : AddSubgroup G) (hle : K' ≤ K)
    (q : K →+ H) (hs : Function.Surjective q)
    (hker : q.ker = K'.comap K.subtype)
    (C : AddSubgroup H) (hC : (L.comap K.subtype).map q ≤ C) :
    C.index ∣ (L ⊔ K').relIndex (L ⊔ K) := by
  rw [index_filtration_step_image _ _ _ hle _ hs hker]
  exact AddSubgroup.index_dvd_of_le hC
end FibonacciSpacing
