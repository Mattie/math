module

public import Mathlib.GroupTheory.Index

@[expose] public section

namespace FibonacciSpacing

section ProductIndex

variable {G H D : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup D]

/-- The index of a joint image, factored by the first projection. -/
theorem index_range_prod (f : D →+ G) (g : D →+ H) :
    (f.prod g).range.index = f.range.index * (g.comp f.ker.subtype).range.index := by
  let L := (f.prod g).range
  let p := AddMonoidHom.fst G H
  let j := AddMonoidHom.inr G H
  have hp : p.range = ⊤ := AddMonoidHom.range_eq_top.mpr fun x => ⟨(x, 0), rfl⟩
  have hj : j.range = p.ker := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rfl
    · intro hx
      have hx' : x.1 = 0 := hx
      exact ⟨x.2, Prod.ext hx'.symm rfl⟩
  have hmap : L.map p = f.range := by
    rw [AddMonoidHom.map_range]
    rfl
  have hcomap : L.comap j = (g.comp f.ker.subtype).range := by
    ext y
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨⟨x, congrArg Prod.fst hx⟩, congrArg Prod.snd hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨x.val, Prod.ext x.property hx⟩
  have hrel : L.relIndex p.ker = (g.comp f.ker.subtype).range.index := by
    have h' := AddSubgroup.relIndex_comap L j (⊤ : AddSubgroup H)
    rw [AddSubgroup.relIndex_top_right, hcomap, AddSubgroup.map_top, hj] at h'
    exact h'.symm
  have he := L.index_map p
  rw [hp, AddSubgroup.index_top, mul_one, hmap] at he
  have ht := AddSubgroup.relIndex_mul_index (H := L) (K := L ⊔ p.ker) le_sup_left
  rw [AddSubgroup.relIndex_sup_left, hrel, ← he, mul_comm] at ht
  exact ht.symm

end ProductIndex

end FibonacciSpacing
