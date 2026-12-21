module

public import NoBase

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin
namespace FibFrame.Packed

theorem norm_order_ne {r : O} (hr : r ≠ 0) : r.norm ≠ 0 := by
  intro h
  have hs := QuadraticAlgebra.algebraMap_norm_eq_mul_star r
  rw [h,map_zero] at hs
  have hz := congrArg goldenOrderIncl hs.symm
  rw [map_mul,map_zero] at hz
  have hn : goldenOrderIncl r ≠ 0 := (incl_injective.ne hr).trans_eq (map_zero _)
  have hn' : star r ≠ 0 := star_ne_zero.mpr hr
  have hs' : goldenOrderIncl (star r) ≠ 0 := (incl_injective.ne hn').trans_eq (map_zero _)
  exact mul_ne_zero hn hs' hz

theorem lift_constant {a d : O[X]} {r : O} (hr : r ≠ 0)
    (h : ∃ u v : O[X], a*u + d*v = C r) :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ u v : O[X], u*a + v*d = C (z:O) := by
  obtain ⟨u,v,he⟩ := h
  refine ⟨r.norm,norm_order_ne hr,C (star r) * u,C (star r) * v,?_⟩
  have hz : (r.norm:O) = r * star r := by
    have h := QuadraticAlgebra.algebraMap_norm_eq_mul_star r
    rw [algebraMap_int_eq] at h
    exact h
  rw [hz,C_mul]
  linear_combination C (star r) * he

theorem integral_pivot :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ u v : O[X],
      u * primitiveMatrix.a + v * primitiveMatrix.d = C (z:O) := by
  let _ : Fact (Nat.Prime 71) := ⟨by decide⟩
  have h := resultant_ne_zero _ _ coprime_residue
  rw [degree_A_map,degree_D_map,resultant_map_map] at h
  have hr : resultant candidateA.poly candidateD.poly 565 578 ≠ 0 :=
    fun e => h (by rw [e,map_zero])
  obtain ⟨u,v,_,_,hbez⟩ := exists_mul_add_mul_eq_C_resultant
    candidateA.poly candidateD.poly
    (candidateA.safe.deg.trans (by decide +kernel : candidateA.degree ≤ 565))
    (candidateD.safe.deg.trans (by decide +kernel : candidateD.degree ≤ 578))
    (Or.inl (by decide))
  exact lift_constant (a := candidateA.poly) (d := candidateD.poly) hr ⟨u,v,hbez⟩

end FibFrame.Packed
