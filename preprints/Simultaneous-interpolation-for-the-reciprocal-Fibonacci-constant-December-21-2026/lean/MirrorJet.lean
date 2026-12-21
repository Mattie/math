module

public import MirrorMatrix
public import JetFibonacciArithmetic

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin
open scoped goldenRatio
namespace FibFrame.Packed

theorem plus_conjugate (z : GoldenField) :
    goldenEmbPlus (conjugate z) = goldenEmbMinus z := by
  rw [goldenEmbPlus_apply,goldenEmbMinus_apply]
  change ((star z).re : ℝ) + ((star z).im : ℝ)*φ = _
  rw [QuadraticAlgebra.re_star,QuadraticAlgebra.im_star,one_mul]
  push_cast
  linear_combination -(z.im:ℝ) * Real.goldenRatio_add_goldenConj

theorem conjugate_poly_twice (p : GoldenField[X]) :
    conjugatePoly (conjugatePoly p) = p := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  simp only [conjugatePoly,coe_mapRingHom,coeff_map,conj_twice]

theorem residual_map {K L : Type*} [Field K] [Field L] (f : K →+* L)
    {c : K} {M : Block K[X]} {z : K[X]} {J : ℕ}
    (hz : X^J ∣ jetResidual c M.a M.b M.c M.d z) :
    let N := M.map (mapRingHom f)
    X^J ∣ jetResidual (f c) N.a N.b N.c N.d (z.map f) := by
  simpa only [jetResidual,Block.map,coe_mapRingHom,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_comp,Polynomial.map_sub,Polynomial.map_add,
    Polynomial.map_mul,Polynomial.map_C] using map_dvd (mapRingHom f) hz

theorem residual_scale {K : Type*} [Field K] {c k : K} (hk : k ≠ 0)
    {M : Block K[X]} {z : K[X]} {J : ℕ}
    (hz : X^J ∣ jetResidual c (M.scale (C k)).a (M.scale (C k)).b
      (M.scale (C k)).c (M.scale (C k)).d z) :
    X^J ∣ jetResidual c M.a M.b M.c M.d z := by
  have he : jetResidual c (M.scale (C k)).a (M.scale (C k)).b
      (M.scale (C k)).c (M.scale (C k)).d z =
      C k * jetResidual c M.a M.b M.c M.d z := by
    simp only [jetResidual,Block.scale]
    ring
  rw [he] at hz
  exact (((isUnit_iff_ne_zero.mpr hk).map C).dvd_mul_left).mp hz

theorem conjugate_plus (J : ℕ) : conjugatePoly (plusJet.trunc J) = minusJet.trunc J := by
  have hh := residual_map (M:=reverseT) conjugate (plusJet_trunc_residual J)
  dsimp only at hh
  rw [show jetTau = Gates.τ by rfl,map_inv₀,conj_τ,inv_inv,← show jetTau = Gates.τ by rfl,
    show mapRingHom conjugate = conjugatePoly by rfl,mirror_matrix] at hh
  have ha : X ∣ T.a := (by simpa only [pow_one] using
    (pow_dvd_pow (X:GoldenField[X]) (by decide : 1 ≤ 13)) : X ∣ X^13).trans trailing_a
  have hb : X ∣ T.b := (by simpa only [pow_one] using
    (pow_dvd_pow (X:GoldenField[X]) (by decide : 1 ≤ 6)) : X ∣ X^6).trans trailing_b
  have hd := projective_jet_unique jetTau ha hb trailing_d (minusJet_trunc_residual J)
    (residual_scale (M:=T) mirrorRatio_ne hh)
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  by_cases hi : i < J
  · have he := X_pow_dvd_iff.mp hd i hi
    rw [coeff_sub,sub_eq_zero] at he
    exact he
  · simp [conjugatePoly,PowerSeries.coeff_trunc,hi]

theorem conjugate_minus (J : ℕ) : conjugatePoly (minusJet.trunc J) = plusJet.trunc J := by
  rw [← conjugate_plus,conjugate_poly_twice]

theorem swap_embedding (p : GoldenField[X]) :
    p.map goldenEmbMinus = (conjugatePoly p).map goldenEmbPlus := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  simp [conjugatePoly,plus_conjugate]

theorem conjugate_coeff (i : ℕ) :
    conjugate (PowerSeries.coeff i plusJet) = PowerSeries.coeff i minusJet := by
  have hh := congrArg (fun p : GoldenField[X] => p.coeff i) (conjugate_plus (i+1))
  simpa [conjugatePoly,PowerSeries.coeff_trunc] using hh

end FibFrame.Packed
