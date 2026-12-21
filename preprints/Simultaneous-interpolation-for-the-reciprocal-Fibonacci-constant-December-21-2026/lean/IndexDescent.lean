module

public import IndexCRT
public import Mathlib.Data.Nat.Totient

@[expose] public section

namespace FibonacciSpacing
open scoped BigOperators

variable {A B I : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype I]

/-- In basis coordinates for a finite free extension, the index becomes
the original index raised to the extension degree. -/
theorem index_extension_coordinates (e : B ≃+ (I → A))
    (L : AddSubgroup A) (L' : AddSubgroup B)
    (hL : L'.map e.toAddMonoidHom = AddSubgroup.pi Set.univ (fun _ : I => L)) :
    L'.index = L.index ^ Fintype.card I := by
  have hi : (L'.map e.toAddMonoidHom).index = L'.index :=
    AddSubgroup.index_map_equiv L' e
  rw [← hi, hL, AddSubgroup.index_pi,
    Finset.prod_const, Finset.card_univ]

/-- A divisibility by an extension-degree power descends to the base
index. This also works with infinite-index convention, where the index is zero. -/
theorem index_divisibility_descends [Nonempty I] (e : B ≃+ (I → A))
    (L : AddSubgroup A) (L' : AddSubgroup B)
    (hL : L'.map e.toAddMonoidHom = AddSubgroup.pi Set.univ (fun _ : I => L))
    (m : ℕ) (h : m ^ Fintype.card I ∣ L'.index) : m ∣ L.index := by
  rw [index_extension_coordinates e L L' hL] at h
  exact (Nat.pow_dvd_pow_iff Fintype.card_ne_zero).mp h

end FibonacciSpacing
