module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Algebra.Polynomial.Div

@[expose] public section

namespace FibonacciSpacing
open Polynomial

section PolynomialConditions

variable {R K I : Type*} [CommRing R] [Field K] [DecidableEq I]

omit [DecidableEq I] in
/-- Distinct moduli need only be coprime over the fraction field.
Monicity transports the product divisibility back to the integral ring. -/
theorem monic_prod_dvd (f : R →+* K) (hf : Function.Injective f)
    (s : Finset I) (G : I → R[X]) (A : R[X])
    (hm : ∀ i ∈ s, (G i).Monic)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime ((G i).map f) ((G j).map f))
    (hd : ∀ i ∈ s, G i ∣ A) :
    (∏ i ∈ s, G i) ∣ A := by
  apply (Polynomial.map_dvd_map f hf (monic_prod_of_monic s G hm)).mp
  change Polynomial.mapRingHom f (∏ i ∈ s, G i) ∣ _
  rw [map_prod]
  exact Finset.prod_dvd_of_coprime hc fun i hi => map_dvd (Polynomial.mapRingHom f) (hd i hi)

/-- Pass product divisibility through the power-basis quotient as membership
in the image of multiplication by the product. -/
theorem quotient_mul_range {R : Type*} [CommRing R] (G P A : R[X])
    (h : P ∣ A) : ∃ a : AdjoinRoot G, AdjoinRoot.mk G A = AdjoinRoot.mk G P * a := by
  obtain ⟨B, rfl⟩ := h
  exact ⟨AdjoinRoot.mk G B, map_mul _ _ _⟩

end PolynomialConditions

end FibonacciSpacing
