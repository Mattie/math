module

public import GoldenPrimitive
public import ThinEnds
public import ThinJet

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
open Thin Polynomial
namespace FibFrame.Packed

theorem degree_code (p : Code) {n : ℕ} (h : p.degree ≤ n) :
    (inclPoly p.poly).natDegree ≤ n :=
  natDegree_map_le.trans (p.safe.deg.trans h)

theorem degree_a : T.a.natDegree ≤ 565 := degree_code candidateA (by decide +kernel)
theorem degree_b : T.b.natDegree ≤ 572 := degree_code candidateB (by decide +kernel)
theorem degree_c : T.c.natDegree ≤ 571 := degree_code candidateC (by decide +kernel)
theorem degree_d : T.d.natDegree ≤ 578 := degree_code candidateD (by decide +kernel)

theorem incl_X : inclPoly X = X := map_X goldenOrderIncl
theorem incl_C (a : O) : inclPoly (C a) = C (goldenOrderIncl a) := map_C goldenOrderIncl

theorem trailing_a : X^13 ∣ T.a := by
  change X^13 ∣ inclPoly candidateA.poly
  rw [candidateA,Code.poly_mul,Code.poly_term,map_mul,map_pow,incl_X]
  exact dvd_mul_right _ _

theorem trailing_b : X^6 ∣ T.b := by
  change X^6 ∣ inclPoly candidateB.poly
  rw [candidateB,Code.poly_mul,Code.poly_term,map_mul,map_pow,incl_X]
  exact dvd_mul_right _ _

theorem trailing_c : X^7 ∣ T.c := by
  change X^7 ∣ inclPoly candidateC.poly
  rw [candidateC,Code.poly_mul,Code.poly_term,map_mul,map_pow,incl_X]
  exact dvd_mul_right _ _

theorem d_expand : T.d =
    (C (goldenOrderIncl lowD) + X * inclPoly middleD.poly) + X^578 * C (goldenOrderIncl highD) := by
  change inclPoly candidateD.poly = _
  simp only [candidateD,coreD,Code.poly_mul,Code.poly_add,Code.poly_term,Code.poly_const,
    pow_zero,one_mul,pow_one,map_add,map_mul,map_pow,incl_X,incl_C]

theorem low_ne : goldenOrderIncl lowD ≠ 0 := by
  intro h
  have hh := congrArg QuadraticAlgebra.re h
  change (lowD.re:ℚ) = 0 at hh
  norm_num [lowD] at hh

theorem high_ne : goldenOrderIncl highD ≠ 0 := by
  intro h
  have hh := congrArg QuadraticAlgebra.re h
  change (highD.re:ℚ) = 0 at hh
  norm_num [highD] at hh

theorem trailing_d : T.d.coeff 0 ≠ 0 := by
  rw [d_expand,coeff_add,coeff_add,coeff_X_mul_zero,mul_coeff_zero,coeff_X_pow]
  simpa using low_ne

theorem leading_d : T.d.coeff 578 ≠ 0 := by
  have hm : (inclPoly middleD.poly).natDegree ≤ 576 := degree_code middleD (by decide +kernel)
  rw [d_expand,coeff_add,coeff_add,coeff_X_mul,coeff_eq_zero_of_natDegree_lt
    (show (inclPoly middleD.poly).natDegree < 577 by omega),coeff_C,
    mul_comm (X^578),coeff_C_mul_X_pow]
  simpa using high_ne

theorem reflected_dvd {K : Type*} [Field K] {p : K[X]} {n k : ℕ}
    (h : p.natDegree + k ≤ n) : X^k ∣ p.reflect n := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [coeff_reflect, revAt_le (by omega)]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem reverse_a : X^13 ∣ T.a.reflect 578 :=
  reflected_dvd (Nat.add_le_add_right degree_a 13)
theorem reverse_b : X^6 ∣ T.b.reflect 578 :=
  reflected_dvd (Nat.add_le_add_right degree_b 6)
theorem reverse_c : X^7 ∣ T.c.reflect 578 :=
  reflected_dvd (Nat.add_le_add_right degree_c 7)
theorem reverse_d : (T.d.reflect 578).coeff 0 ≠ 0 := by
  rw [coeff_reflect,revAt_le (by decide : 0 ≤ 578), Nat.sub_zero]
  exact leading_d

end FibFrame.Packed
