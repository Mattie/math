module

public import JetFibonacci
public import JetGoldenIntegral

@[expose] public section

open Polynomial
open scoped PowerSeries

namespace FibFrame.Packed

open Thin

theorem jetTau_in_order : jetTau ∈ Set.range goldenOrderIncl := by
  refine ⟨-(QuadraticAlgebra.omega : GoldenOrder)^2, ?_⟩
  simpa only [goldenX, pow_one, jetTau] using goldenX_order 1

theorem jetTau_inv_in_order : jetTau⁻¹ ∈ Set.range goldenOrderIncl := by
  have hα : goldenAlpha⁻¹ = goldenAlpha-1 := by
    apply mul_left_cancel₀ goldenAlpha_ne_zero
    rw [mul_inv_cancel₀ goldenAlpha_ne_zero]
    linear_combination -goldenAlpha_sq
  have hω : goldenOrderIncl (QuadraticAlgebra.omega : GoldenOrder) = goldenAlpha :=
    QuadraticAlgebra.mapRingHom_omega (Int.castRingHom ℚ) (1 : ℤ) (1 : ℤ)
  refine ⟨-((QuadraticAlgebra.omega : GoldenOrder)-1)^2, ?_⟩
  rw [map_neg, map_pow, map_sub, map_one, hω, jetTau, inv_neg, ← inv_pow, hα]

theorem jetTau_pow_ne_one (n : ℕ) (hn : 0 < n) : jetTau^n ≠ 1 := by
  intro h
  apply jet_pow_ne_one _ minus_scale_small.ne n hn
  simpa only [map_pow, map_one] using congrArg goldenEmbMinus h

theorem jetTau_inv_pow_ne_one (n : ℕ) (hn : 0 < n) : (jetTau⁻¹)^n ≠ 1 := by
  intro h
  apply jet_pow_ne_one _ plus_scale_small.ne n hn
  simpa only [map_pow, map_one] using congrArg goldenEmbPlus h

theorem minusJet_arithmetic :
    ∃ D : ℕ, 0 < D ∧ ∀ n, ∃ z : GoldenOrder,
      goldenOrderIncl z = (D : GoldenField)^n * PowerSeries.coeff n minusJet := by
  have ha : T.a.coeff 0 = 0 := X_pow_dvd_iff.mp trailing_a 0 (by decide)
  have hb : X ∣ T.b :=
    (by simpa only [pow_one] using (pow_dvd_pow (X : GoldenField[X]) (by decide : 1 ≤ 6)) :
      X ∣ X^6).trans trailing_b
  have hc : X ∣ T.c :=
    (by simpa only [pow_one] using (pow_dvd_pow (X : GoldenField[X]) (by decide : 1 ≤ 7)) :
      X ∣ X^7).trans trailing_c
  exact golden_transferSlope_integral jetTau jetTau_in_order primitiveMatrix.a primitiveMatrix.b
    primitiveMatrix.c primitiveMatrix.d jetTau_pow_ne_one (by decide : 0 < 389)
    ha hb hc det_trailing trailing_d

theorem plusJet_arithmetic :
    ∃ D : ℕ, 0 < D ∧ ∀ n, ∃ z : GoldenOrder,
      goldenOrderIncl z = (D : GoldenField)^n * PowerSeries.coeff n plusJet := by
  have hA : (primitiveMatrix.a.reflect 578).map goldenOrderIncl = reverseT.a := by
    rw [← reflect_map]
    rfl
  have hB : (primitiveMatrix.b.reflect 578).map goldenOrderIncl = reverseT.b := by
    rw [← reflect_map]
    rfl
  have hC : (primitiveMatrix.c.reflect 578).map goldenOrderIncl = reverseT.c := by
    rw [← reflect_map]
    rfl
  have hD : (primitiveMatrix.d.reflect 578).map goldenOrderIncl = reverseT.d := by
    rw [← reflect_map]
    rfl
  have ha : reverseT.a.coeff 0 = 0 := X_pow_dvd_iff.mp reverse_a 0 (by decide)
  have hb : X ∣ reverseT.b :=
    (by simpa only [pow_one] using (pow_dvd_pow (X : GoldenField[X]) (by decide : 1 ≤ 6)) :
      X ∣ X^6).trans reverse_b
  have hc : X ∣ reverseT.c :=
    (by simpa only [pow_one] using (pow_dvd_pow (X : GoldenField[X]) (by decide : 1 ≤ 7)) :
      X ∣ X^7).trans reverse_c
  have h := golden_transferSlope_integral jetTau⁻¹ jetTau_inv_in_order
    (primitiveMatrix.a.reflect 578) (primitiveMatrix.b.reflect 578)
    (primitiveMatrix.c.reflect 578) (primitiveMatrix.d.reflect 578)
    jetTau_inv_pow_ne_one (by decide : 0 < 389)
    (by simpa only [hA] using ha) (by simpa only [hB] using hb) (by simpa only [hC] using hc)
    (by simpa only [hA,hB,hC,hD,Block.det] using det_reverse_trailing) (by simpa only [hD, reverseT] using reverse_d)
  simpa only [hA,hB,hC,hD,plusJet] using h

theorem minusJet_trunc_residual (J : ℕ) :
    X^J ∣ jetResidual jetTau T.a T.b T.c T.d (minusJet.trunc J) := by
  have hb : X ∣ T.b :=
    (by simpa only [pow_one] using (pow_dvd_pow (X : GoldenField[X]) (by decide : 1 ≤ 6)) :
      X ∣ X^6).trans trailing_b
  have hc : X ∣ T.c :=
    (by simpa only [pow_one] using (pow_dvd_pow (X : GoldenField[X]) (by decide : 1 ≤ 7)) :
      X ∣ X^7).trans trailing_c
  exact transferSlope_trunc jetTau jetTau_pow_ne_one (by decide : 0 < 389) hc hb det_trailing trailing_d J

theorem plusJet_trunc_residual (J : ℕ) :
    X^J ∣ jetResidual jetTau⁻¹ reverseT.a reverseT.b reverseT.c reverseT.d (plusJet.trunc J) := by
  have hb : X ∣ reverseT.b :=
    (by simpa only [pow_one] using (pow_dvd_pow (X : GoldenField[X]) (by decide : 1 ≤ 6)) :
      X ∣ X^6).trans reverse_b
  have hc : X ∣ reverseT.c :=
    (by simpa only [pow_one] using (pow_dvd_pow (X : GoldenField[X]) (by decide : 1 ≤ 7)) :
      X ∣ X^7).trans reverse_c
  exact transferSlope_trunc jetTau⁻¹ jetTau_inv_pow_ne_one (by decide : 0 < 389)
    hc hb det_reverse_trailing reverse_d J

end FibFrame.Packed
