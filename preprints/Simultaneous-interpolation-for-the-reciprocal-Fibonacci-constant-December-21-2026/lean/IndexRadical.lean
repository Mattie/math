module

public import IndexEvalCharge
public import SampleUnitTests
public import RawCode

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial
open scoped BigOperators
namespace FibFrame
open FibonacciSample FibonacciPrimary FibonacciSpacing

theorem indexReduce_surjective (p e : ℕ) : Function.Surjective (reduce p e) := by
  intro z
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective z.re
  obtain ⟨b,hb⟩ := ZMod.intCast_surjective z.im
  exact ⟨⟨a,b⟩,QuadraticAlgebra.ext ha hb⟩

theorem indexReduce_q (p e : ℕ) :
    reduce p e Packed.q = (ratioU (ZMod (p^e)) : ModGolden p e) := by
  let R := ZMod (p^e)
  change reduce p e (-Packed.beta^2) = _
  have hb : reduce p e Packed.beta = beta R := by
    change reduce p e (1-Packed.alpha) = 1-alpha R
    rw [map_sub,map_one]
    congr 1
    apply QuadraticAlgebra.ext
    · exact Int.cast_zero
    · exact Int.cast_one
  rw [map_neg,map_pow,hb]
  simp only [ratioU,div_eq_mul_inv,Units.val_mul]
  change -(beta R)^2 = beta R*(-beta R)
  ring

theorem indexModGolden_card (p e : ℕ) : Nat.card (ModGolden p e) = (p^e)^2 := by
  rw [Nat.card_congr (QuadraticAlgebra.equivProd 1 1),Nat.card_prod,Nat.card_zmod,pow_two]

def indexRadicalPoly {R : Type*} [CommRing R] (n : ℕ) (a : Rˣ) : R[X] :=
  X^n-C a.val

abbrev indexRadical {R : Type*} [CommRing R] (n : ℕ) (a : Rˣ) :=
  AdjoinRoot (indexRadicalPoly n a)

theorem indexRadical_monic {R : Type*} [CommRing R] (n : ℕ) (a : Rˣ) (hn : n ≠ 0) :
    (indexRadicalPoly n a).Monic := monic_X_pow_sub_C _ hn

theorem indexRadical_degree {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) (a : Rˣ) :
    (indexRadicalPoly n a).natDegree = n := natDegree_X_pow_sub_C _

theorem indexRadical_power {R : Type*} [CommRing R] (n : ℕ) (a : Rˣ) :
    (AdjoinRoot.root (indexRadicalPoly n a))^n = algebraMap R (indexRadical n a) a := by
  apply sub_eq_zero.mp
  change (AdjoinRoot.mk (indexRadicalPoly n a) X)^n - AdjoinRoot.mk _ (C a.val) = 0
  rw [← map_pow,← map_sub]
  exact AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)

theorem indexRadical_isUnit {R : Type*} [CommRing R] (n : ℕ) (a : Rˣ) (hn : n ≠ 0) :
    IsUnit (AdjoinRoot.root (indexRadicalPoly n a)) := by
  have h : IsUnit ((AdjoinRoot.root (indexRadicalPoly n a))^n) := by
    rw [indexRadical_power]
    exact a.isUnit.map _
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ] at h
  exact isUnit_of_mul_isUnit_right h

def indexRadical_unit {R : Type*} [CommRing R] (n : ℕ) (a : Rˣ) (hn : n ≠ 0) :
    (indexRadical n a)ˣ := (indexRadical_isUnit n a hn).unit

theorem indexRadical_unit_val {R : Type*} [CommRing R] (n : ℕ) (a : Rˣ) (hn : n ≠ 0) :
    ↑(indexRadical_unit n a hn) = AdjoinRoot.root (indexRadicalPoly n a) :=
  IsUnit.unit_spec _

theorem indexRadical_unit_pow {R : Type*} [CommRing R] (n : ℕ) (a : Rˣ) (hn : n ≠ 0) :
    indexRadical_unit n a hn ^ n = a.map (algebraMap R (indexRadical n a)).toMonoidHom := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,indexRadical_unit_val]
  exact indexRadical_power n a

def indexRadical_basis {R : Type*} [CommRing R] [Nontrivial R]
    (n : ℕ) (a : Rˣ) (hn : n ≠ 0) :
    Module.Basis (Fin n) R (indexRadical n a) :=
  (AdjoinRoot.powerBasis' (indexRadical_monic n a hn)).basis.reindex
    (finCongr (indexRadical_degree n a))

theorem indexRadical_card {R : Type*} [CommRing R] [Nontrivial R]
    (n : ℕ) (a : Rˣ) (hn : n ≠ 0) :
    Nat.card (indexRadical n a) = Nat.card R ^ n := by
  rw [Nat.card_congr (indexRadical_basis n a hn).equivFun.toEquiv,Nat.card_fun,Nat.card_fin]

theorem indexRadical_span (p e n : ℕ) [Nontrivial (ModGolden p e)]
    (a : (ModGolden p e)ˣ) (hn : n ≠ 0) (s : indexRadical n a) :
    ∃ v : Fin n → Packed.O, s = ∑ j, indexRadical_basis n a hn j *
      ((algebraMap (ModGolden p e) _).comp (reduce p e)) (v j) := by
  let B := indexRadical_basis n a hn
  choose v hv using fun j => indexReduce_surjective p e (B.repr s j)
  refine ⟨v,?_⟩
  simp only [RingHom.comp_apply,hv]
  calc
    s = ∑ j, (B.repr s j) • B j := (B.sum_repr s).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Algebra.smul_def,mul_comm]

end FibFrame
