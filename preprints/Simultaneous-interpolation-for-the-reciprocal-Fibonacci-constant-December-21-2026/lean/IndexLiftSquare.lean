module

public import IndexGatePrime

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial
namespace FibFrame.Gates

theorem indexLift_cancel {R S : Type*} [CommRing R] [CommRing S] [Finite S]
    (f : R →+* S) {Q Y : R} (hQ : IsUnit (f Q))
    (hY : Q*Y ∈ (RingHom.ker f)^2) : Y ∈ (RingHom.ker f)^2 := by
  let u := hQ.unit
  let m := orderOf u
  have hm : 0 < m := orderOf_pos u
  let V := Q^(m-1)
  let E := 1-V*Q
  have hE : E ∈ RingHom.ker f := by
    change f (1-Q^(m-1)*Q) = 0
    rw [← pow_succ,Nat.sub_add_cancel (by omega),map_sub,map_one,map_pow,
      ← IsUnit.unit_spec hQ,← Units.val_pow_eq_pow_val]
    change 1-(↑(u^orderOf u):S) = 0
    rw [pow_orderOf_eq_one]
    simp
  have hE₂ : E^2 ∈ (RingHom.ker f)^2 := by
    rw [pow_two,pow_two]
    exact Ideal.mul_mem_mul hE hE
  have hh := Ideal.add_mem _ (Ideal.mul_mem_left _ ((1+E)*V) hY)
    (Ideal.mul_mem_right Y _ hE₂)
  convert hh using 1
  dsimp [E]
  ring

theorem indexLift_cancel_eval {p e d : ℕ} (h : IndexRootParameters p e d) (j : IndexLabel)
    {Q Y : Packed.O[X]} (hQ : IsUnit (indexEval p e d j Q))
    (hY : Q*Y ∈ (RingHom.ker (indexEval p e d j))^2) :
    Y ∈ (RingHom.ker (indexEval p e d j))^2 := by
  let := h.nontrivial_base
  let : NeZero (p^e) := ⟨pow_ne_zero _ h.prime_nat.ne_zero⟩
  let : Finite (FibonacciSample.ModGolden p e) :=
    Finite.of_injective (QuadraticAlgebra.equivProd 1 1) (QuadraticAlgebra.equivProd 1 1).injective
  let B := indexRadical_basis _ (indexRootCoeff p e d) (indexRootDegree_ne d)
  let : Finite (IndexRootRing p e d) := Finite.of_injective B.equivFun B.equivFun.injective
  exact indexLift_cancel (indexEval p e d j) hQ hY

variable {N : ℕ}

/-- A second charge at a root requires a product of two first-order
vanishings, modulo the gate relation. -/
def IndexDoubleCharged (b : Fin N → Cell) (i : Fin N) (p e d : ℕ) (a : IndexLabel) : Prop :=
  ∀ (A : Packed.O[X] × Packed.O[X]) (Y : Packed.O[X]),
    (∀ j : Fin N, j < i → indexOutput b A j = 0) →
    indexPrior b i * Y = indexOut (b i) A →
    Y ∈ (RingHom.ker (indexEval p e d a))^2 ⊔ Ideal.span {indexGate (b i)}

theorem IndexDoubleCharged.of_square {b : Fin N → Cell} {i : Fin N} {p e d : ℕ} {a : IndexLabel}
    (h : ∀ (A : Packed.O[X] × Packed.O[X]) (Y : Packed.O[X]),
      (∀ j : Fin N, j < i → indexOutput b A j = 0) →
      indexPrior b i * Y = indexOut (b i) A →
      Y ∈ (RingHom.ker (indexEval p e d a))^2) :
    IndexDoubleCharged b i p e d a :=
  fun A Y hA hY => (show (RingHom.ker (indexEval p e d a))^2 ≤ _ from le_sup_left) (h A Y hA hY)

theorem indexLift_mem_square {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {U V : R} (hU : f U = 0) (hV : f V = 0) : U*V ∈ (RingHom.ker f)^2 := by
  rw [pow_two]
  exact Ideal.mul_mem_mul (RingHom.mem_ker.mpr hU) (RingHom.mem_ker.mpr hV)

end FibFrame.Gates
