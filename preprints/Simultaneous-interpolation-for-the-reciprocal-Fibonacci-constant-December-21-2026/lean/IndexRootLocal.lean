module

public import IndexRootRing
public import IndexPrimitiveDouble
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.LocalProperties.Submodule

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciSample FibonacciPrimary
namespace FibFrame
universe u

structure IndexRootParameters (p e d : ℕ) : Prop where
  d_pos : 0 < d
  prime : p ∈ newPrimes d
  prime_two : ¬ p ∣ 2
  prime_five : ¬ p ∣ 5
  prime_fourteen : ¬ p ∣ 14
  e_pos : 0 < e
  e_le : e ≤ (Nat.fib d).factorization p

variable {p e d : ℕ}

theorem IndexRootParameters.prime_nat (h : IndexRootParameters p e d) : p.Prime :=
  (new_exponent h.d_pos h.prime).1

theorem IndexRootParameters.nontrivial_base (h : IndexRootParameters p e d) :
    Nontrivial (ModGolden p e) := by
  let : Fact (1 < p^e) := ⟨one_lt_pow₀ h.prime_nat.one_lt h.e_pos.ne'⟩
  infer_instance

theorem IndexRootParameters.z_coeff (h : IndexRootParameters p e d) :
    indexRootReduce p e d Packed.q = (indexRootZ p e d : IndexRootRing p e d)^2 :=
  indexRootZ_coeff p e d h.d_pos h.prime h.prime_five h.e_pos h.e_le

theorem IndexRootParameters.z_neg (h : IndexRootParameters p e d) :
    indexRootZ p e d ^ d = -1 :=
  indexRootZ_neg_one p e d h.d_pos h.prime h.prime_two h.prime_five h.e_pos h.e_le

theorem indexRoot_map_unit (h : IndexRootParameters p e d) {R : Type*} [CommRing R]
    (f : IndexRootRing p e d →+* R) {n : ℕ} (hn : ¬ p ∣ n) : IsUnit (n:R) := by
  rw [← map_natCast (f.comp (indexRootBase p e d))]
  exact (unit_nat_mod h.prime_nat hn).map _

theorem indexRoot_order_map {R : Type*} [CommRing R] [Nontrivial R]
    (h : IndexRootParameters p e d) (f : IndexRootRing p e d →+* R) :
    orderOf ((indexRootZ p e d).map f.toMonoidHom) = 2*d := by
  apply index_order_twice _ _ h.d_pos
  · rw [← map_pow,indexRootZ_sq p e d h.d_pos h.prime h.prime_five h.e_pos h.e_le]
    exact indexQ_order_map h.d_pos h.prime h.prime_five h.e_pos h.e_le (f.comp (indexRootBase p e d))
  · rw [← map_pow,h.z_neg]
    apply Units.ext
    simp
  · intro he
    have hu := indexRoot_map_unit h f h.prime_two
    have hz : (2:R) = 0 := by linear_combination -he
    change IsUnit (2:R) at hu
    rw [hz] at hu
    exact not_isUnit_zero hu

def indexRootPoint (p e d : ℕ) (w : ℤ) (s : Bool) : (IndexRootRing p e d)ˣ :=
  let x := indexRootY p e d ^ (-w)
  if s then x else -x

theorem indexRootPoint_sq (p e d : ℕ) (w : ℤ) (s : Bool) :
    indexRootPoint p e d w s ^ (2:ℤ) = indexRootZ p e d ^ (-w) := by
  unfold indexRootPoint indexRootZ
  have H : (indexRootY p e d ^ (-w)) ^ 2 = (indexRootY p e d ^ 2) ^ (-w) := by
    rw [← zpow_natCast (indexRootY p e d ^ (-w)),← zpow_natCast (indexRootY p e d),← zpow_mul,← zpow_mul,mul_comm]
  cases s <;> simpa only [Bool.false_eq_true,ite_false,ite_true,zpow_ofNat,neg_sq] using H

theorem indexUnit_of_fields {S : Type u} [CommRing S] (a : S)
    (h : ∀ (K : Type u) [Field K] (f : S →+* K), f a ≠ 0) : IsUnit a := by
  by_contra hn
  have hc : Ideal.span ({a} : Set S) ≠ ⊤ :=
    mt Ideal.span_singleton_eq_top.mp hn
  obtain ⟨P,hP,hAP⟩ := Ideal.exists_le_maximal _ hc
  let : P.IsMaximal := hP
  let : Field (S ⧸ P) := Ideal.Quotient.field P
  exact h (S ⧸ P) (Ideal.Quotient.mk P)
    (Ideal.Quotient.eq_zero_iff_mem.mpr (hAP (Ideal.subset_span (by simp))))

theorem indexEqZero_of_locals {S : Type u} [CommRing S] (a : S)
    (h : ∀ (T : Type u) [CommRing T] [IsLocalRing T] (f : S →+* T), f a = 0) :
    a = 0 := by
  apply Module.eq_zero_of_localization_maximal
    (fun P _ => Localization.AtPrime P)
    (fun P _ => Algebra.linearMap S (Localization.AtPrime P)) a
  intro P hP
  exact h (Localization.AtPrime P) (algebraMap S (Localization.AtPrime P))

theorem indexRootPoint_separate (h : IndexRootParameters p e d) (w v : ℤ) (s t : Bool)
    (hne : ¬ (2*(d:ℤ)) ∣ (w-v) ∨ w = v ∧ s ≠ t) :
    IsUnit ((indexRootPoint p e d w s : IndexRootRing p e d) -
      (indexRootPoint p e d v t : IndexRootRing p e d)) := by
  apply indexUnit_of_fields
  intro K _ f hEq
  have hz := indexRoot_order_map h f
  have hh : (indexRootPoint p e d w s).map f.toMonoidHom =
      (indexRootPoint p e d v t).map f.toMonoidHom := by
    apply Units.ext
    exact sub_eq_zero.mp (by simpa only [map_sub,Units.coe_map,RingHom.coe_toMonoidHom] using hEq)
  rcases hne with hd|⟨rfl,hs⟩
  · let z := (indexRootZ p e d).map f.toMonoidHom
    have hpow (W : ℤ) (S : Bool) :
        ((indexRootPoint p e d W S).map f.toMonoidHom) ^ (2:ℤ) = z ^ (-W) := by
      rw [← map_zpow,indexRootPoint_sq,map_zpow]
    have hpw : z ^ (-w) = z ^ (-v) :=
      (hpow w s).symm.trans ((congrArg (fun u : Kˣ => u^(2:ℤ)) hh).trans (hpow v t))
    have HH := (Int.modEq_iff_dvd.mp (zpow_eq_zpow_iff_modEq.mp hpw))
    rw [show orderOf z = 2*d from hz,Nat.cast_mul,Nat.cast_ofNat,show -v - -w = w-v by ring] at HH
    exact hd HH
  · have h2 := indexRoot_map_unit h f h.prime_two
    have H := congrArg Units.val hh
    cases s <;> cases t <;> simp only [ne_eq,not_true_eq_false] at hs ⊢
    all_goals
      simp only [indexRootPoint,Bool.false_eq_true,ite_false,ite_true,Units.coe_map,RingHom.coe_toMonoidHom,Units.val_neg,map_neg] at H
      have hz : f ((indexRootY p e d ^ (-w)).val) ≠ 0 :=
        ((indexRootY p e d ^ (-w)).isUnit.map f).ne_zero
      have hf : (2:K) * f ((indexRootY p e d ^ (-w)).val) = 0 := by
        first | linear_combination H | linear_combination -H
      exact (mul_ne_zero h2.ne_zero hz) hf

end FibFrame
