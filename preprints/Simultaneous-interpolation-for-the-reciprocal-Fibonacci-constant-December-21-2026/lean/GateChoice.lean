module

public import ThinDivisors
public import Block
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section

/- Selection of a short integer column which is nonzero at every root
of a fixed modulus. -/
set_option autoImplicit false
noncomputable section
open Polynomial Thin
namespace FibFrame.Gates

variable {K : Type*} [Field K]

theorem primitive_of_roots (L : Type*) [Field L] [Algebra K L] [IsAlgClosed L]
    {g u v : K[X]} (h : ∀ x : L, aeval x g = 0 → aeval x u ≠ 0 ∨ aeval x v ≠ 0) :
    PrimitiveMod g u v := by
  classical
  have hc : IsCoprime g (EuclideanDomain.gcd u v) := by
    apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L _ _).mpr
    intro x
    refine or_iff_not_imp_left.mpr ?_
    intro hh hz
    have hu := map_dvd (aeval x) (EuclideanDomain.gcd_dvd_left u v)
    have hv := map_dvd (aeval x) (EuclideanDomain.gcd_dvd_right u v)
    rw [hz,zero_dvd_iff] at hu hv
    exact (h x (not_ne_iff.mp hh)).elim (fun e => e hu) (fun e => e hv)
  obtain ⟨a,b,hc⟩ := hc
  rw [EuclideanDomain.gcd_eq_gcd_ab] at hc
  refine ⟨b * EuclideanDomain.gcdA u v,b * EuclideanDomain.gcdB u v,a,?_⟩
  linear_combination -hc

def chooseColumn {R : Type*} [CommRing R] (M : Block R) (j : ℕ) :=
  (M.a + j*M.b,M.c + j*M.d)

def present {R : Type*} [CommRing R] (M : Block R) :=
  M.a ≠ 0 ∨ M.b ≠ 0 ∨ M.c ≠ 0 ∨ M.d ≠ 0

theorem rejected_unique [CharZero K] (M : Block K) (hp : present M)
    (i j : ℕ) (hi : chooseColumn M i = 0) (hj : chooseColumn M j = 0) : i = j := by
  have hi₁ : M.a + i*M.b = 0 := congrArg Prod.fst hi
  have hi₂ : M.c + i*M.d = 0 := congrArg Prod.snd hi
  have hj₁ : M.a + j*M.b = 0 := congrArg Prod.fst hj
  have hj₂ : M.c + j*M.d = 0 := congrArg Prod.snd hj
  by_contra hn
  have hne : (i:K)-(j:K) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
  have hb : M.b = 0 := (mul_eq_zero.mp (show ((i:K)-j)*M.b = 0 by
    linear_combination hi₁ - hj₁)).resolve_left hne
  have hd : M.d = 0 := (mul_eq_zero.mp (show ((i:K)-j)*M.d = 0 by
    linear_combination hi₂ - hj₂)).resolve_left hne
  simp [hb,hd] at hi₁ hi₂
  simp [present,hi₁,hi₂,hb,hd] at hp

theorem choose_exists [CharZero K] (g : K[X]) (hg : g ≠ 0) (M : Block K[X])
    (hp : ∀ x : AlgebraicClosure K, aeval x g = 0 →
      present (M.map (aeval x).toRingHom)) :
    ∃ j : ℕ, j ≤ g.natDegree ∧ PrimitiveMod g (chooseColumn M j).1 (chooseColumn M j).2 := by
  classical
  let L := AlgebraicClosure K
  have he : ∃ j : Fin (g.natDegree+1), ∀ x : L, aeval x g = 0 →
      chooseColumn (M.map (aeval x).toRingHom) j.val ≠ 0 := by
    by_contra! h
    choose z hz hz' using h
    have hz_mem (i) : z i ∈ (g.aroots L).toFinset :=
      Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hg,hz i⟩)
    let f (i : Fin (g.natDegree+1)) := (⟨z i,hz_mem i⟩ : (g.aroots L).toFinset)
    have hf : Function.Injective f := by
      intro i j heq
      have hj := hz' j
      have he' : z i = z j := congrArg Subtype.val heq
      rw [← he'] at hj
      exact Fin.ext (rejected_unique _ (hp _ (hz i)) _ _ (hz' i) hj)
    have hc := Fintype.card_le_of_injective f hf
    rw [Fintype.card_fin,Fintype.card_coe] at hc
    have hle : (g.aroots L).card ≤ g.natDegree :=
      (card_roots' (g.map (algebraMap K L))).trans natDegree_map_le
    exact Nat.not_succ_le_self _ (hc.trans ((Multiset.toFinset_card_le _).trans hle))
  obtain ⟨j,hj⟩ := he
  refine ⟨j.val,Nat.le_of_lt_succ j.isLt,primitive_of_roots L ?_⟩
  intro x hx
  by_contra! h
  apply hj x hx
  apply Prod.ext
  · simpa [chooseColumn,Block.map] using h.1
  · simpa [chooseColumn,Block.map] using h.2

end FibFrame.Gates
