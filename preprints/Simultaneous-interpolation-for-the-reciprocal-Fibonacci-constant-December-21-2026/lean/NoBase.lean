module

public import LeadUnits
public import BezProof
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

@[expose] public section

/- Both diagonal leading coefficients are units in the integral order.
Thus reduction at (71,α−9) preserves both degrees, and our finite
Bézout identity certifies the nonzero resultant in characteristic zero. -/
set_option autoImplicit false
noncomputable section
open Polynomial Thin

namespace FibFrame.Packed

theorem lift_coprime {R K k : Type*} [CommRing R] [Field K] [Field k] (f g : R[X])
    (i : R →+* K) (r : R →+* k) (hi : Function.Injective i)
    (hn : (f.map i).natDegree ≠ 0)
    (hf : (f.map i).natDegree = (f.map r).natDegree)
    (hg : (g.map i).natDegree = (g.map r).natDegree)
    (hco : IsCoprime (f.map r) (g.map r)) : IsCoprime (f.map i) (g.map i) := by
  by_contra h
  have ha : f.map i ≠ 0 := by
    intro hz
    exact hn (by rw [hz,natDegree_zero])
  have hr := resultant_eq_zero_iff.mpr ⟨Or.inl ha,h⟩
  rw [hf,hg,resultant_map_map] at hr
  have h0 := hi (hr.trans (map_zero i).symm)
  have hp := resultant_ne_zero _ _ hco
  rw [resultant_map_map,h0,map_zero] at hp
  exact hp rfl

theorem diagonal_coprime : IsCoprime T.a T.d := by
  let _ : Fact (Nat.Prime 71) := ⟨by decide⟩
  exact lift_coprime candidateA.poly candidateD.poly goldenOrderIncl residue71 incl_injective
    ((degree_A_map _).trans_ne (by decide : 565 ≠ 0))
    ((degree_A_map _).trans (degree_A_map _).symm)
    ((degree_D_map _).trans (degree_D_map _).symm) coprime_residue

theorem diagonal_ne {K : Type*} [CommRing K] [Nontrivial K] (f : GoldenField[X] →+* K) :
    f T.a ≠ 0 ∨ f T.d ≠ 0 := by
  obtain ⟨u,v,h⟩ := diagonal_coprime
  have hh := congrArg f h
  by_contra! he
  simp only [map_add,map_mul,he.1,he.2,mul_zero,add_zero,map_one] at hh
  exact zero_ne_one hh

end FibFrame.Packed
