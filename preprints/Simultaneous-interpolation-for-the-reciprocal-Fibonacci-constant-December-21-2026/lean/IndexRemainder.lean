module

public import IndexNorm
public import IndexCharge

@[expose] public section

namespace FibonacciSpacing
open scoped BigOperators

variable {R I : Type*} [CommRing R] [NoZeroDivisors R] [Module.Free ℤ R] [Module.Finite ℤ R]

/-- A same-sign product supplies its resultant norm and each additional
prime contributes through the preimage after dividing out that product. -/
theorem quotientMul_charges (G P : Polynomial R) (hG : G.Monic)
    (hD : (quotientMulMatrix G P hG).det ≠ 0) (L : AddSubgroup (AdjoinRoot G))
    (hL : ∀ y ∈ L, ∃ z : AdjoinRoot G, y = AdjoinRoot.mk G P * z)
    (s : Finset I) (m : I → ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (m i) (m j))
    (h : ∀ i ∈ s, m i ∣ (L.comap
      (Algebra.lmul ℤ (AdjoinRoot G) (AdjoinRoot.mk G P)).toAddMonoidHom).index) :
    (∏ i ∈ s, m i) * (Algebra.norm ℤ (quotientMulMatrix G P hG).det).natAbs ∣ L.index := by
  let a := (Algebra.lmul ℤ (AdjoinRoot G) (AdjoinRoot.mk G P)).toAddMonoidHom
  have ha : Function.Injective a := quotientMul_injective G P hG hD
  have hLa : L ≤ a.range := by
    intro y hy
    obtain ⟨z, hz⟩ := hL y hy
    exact ⟨z, hz.symm⟩
  have hh := index_multi_charge s m hcop L a ha hLa h
  rwa [quotientMul_index G P hG ha] at hh

end FibonacciSpacing
