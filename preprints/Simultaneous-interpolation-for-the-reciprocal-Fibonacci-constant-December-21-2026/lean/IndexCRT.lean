module

public import IndexCharge
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

namespace FibonacciSpacing

open scoped BigOperators Function

variable {R : Type*} [CommRing R] {I : Type*} [Fintype I]

/-- Independent congruence coordinates contribute the product of their
cardinalities to the conditional index. -/
theorem index_charge_ideals {H : Type*} [AddCommGroup H]
    (L : AddSubgroup H) (a : R →+ H) (ha : Function.Injective a) (hL : L ≤ a.range)
    (J : I → Ideal R) (hJ : Pairwise (IsCoprime on J))
    (h : ∀ z : R, a z ∈ L → ∀ i, z ∈ J i) :
    (∏ i, Nat.card (R ⧸ J i)) * a.range.index ∣ L.index := by
  let e := Ideal.quotientInfRingEquivPiQuotient J hJ
  let q := (e.toRingHom.comp (Ideal.Quotient.mk _)).toAddMonoidHom
  have hq : Function.Surjective q :=
    e.surjective.comp Ideal.Quotient.mk_surjective
  have hker : L.comap a ≤ q.ker := by
    intro z hz
    change e (Ideal.Quotient.mk _ z) = 0
    funext i
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h z hz i)
  have hh := index_mul_charge L a ha hL q hq hker
  rwa [Nat.card_pi] at hh

end FibonacciSpacing
