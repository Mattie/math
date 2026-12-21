module

public import JetFibonacci
public import JetWeightAlgebra

@[expose] public section

open Polynomial
open scoped PowerSeries goldenRatio

namespace FibFrame.Packed

open Thin

noncomputable def forwardPoly (p : GoldenField[X]) : GoldenField[X] :=
  p.comp (C jetTau*X)

noncomputable def forwardJet0 : GoldenField⟦X⟧ :=
  transferSlope jetTau (forwardPoly reverseT.a) (forwardPoly (-reverseT.c))
    (forwardPoly (-reverseT.b)) (forwardPoly reverseT.d)

noncomputable def forwardJet : GoldenField⟦X⟧ :=
  forwardJet0 * (1-plusJet*forwardJet0)⁻¹

theorem forward_det_order :
    X^389 ∣ forwardPoly reverseT.a*forwardPoly reverseT.d -
      forwardPoly (-reverseT.c)*forwardPoly (-reverseT.b) := by
  have h := dvd_scaled_argument jetTau det_reverse_trailing
  change X^389 ∣ (reverseT.a*reverseT.d-reverseT.b*reverseT.c).comp (C jetTau*X) at h
  convert h using 1
  simp only [forwardPoly, sub_comp, mul_comp, neg_comp]
  ring

theorem forward_d_nonzero : (forwardPoly reverseT.d).coeff 0 ≠ 0 := by
  simpa only [forwardPoly, reverseT, comp_C_mul_X_coeff, pow_zero, mul_one] using reverse_d

theorem forwardJet0_quadratic : ∃ R > 0, ∀ n,
    |PowerSeries.coeff n (PowerSeries.map goldenEmbPlus forwardJet0)| ≤
      R^n * jetQuadraticWeight φ 389 n :=
  transferSlope_quadratic_mapped goldenEmbPlus φ jetTau
    (forwardPoly reverseT.a) (forwardPoly (-reverseT.c))
    (forwardPoly (-reverseT.b)) (forwardPoly reverseT.d)
    389 Real.one_lt_goldenRatio (by decide) minus_scale_large forward_det_order forward_d_nonzero

theorem forwardJet0_formal :
    let a : GoldenField⟦X⟧ := forwardPoly reverseT.a
    let b : GoldenField⟦X⟧ := forwardPoly (-reverseT.c)
    let c : GoldenField⟦X⟧ := forwardPoly (-reverseT.b)
    let d : GoldenField⟦X⟧ := forwardPoly reverseT.d
    c+d*forwardJet0-(a+b*forwardJet0)*PowerSeries.rescale jetTau forwardJet0 = 0 := by
  have hpow (n : ℕ) (hn : 0 < n) : jetTau^n ≠ 1 := by
    intro he
    have hz := congrArg goldenEmbMinus he
    rw [map_pow, map_one] at hz
    exact jet_pow_ne_one _ minus_scale_small.ne n hn hz
  have hb : X ∣ forwardPoly (-reverseT.c) := by
    have h : X ∣ reverseT.c :=
      (by simpa only [pow_one] using (pow_dvd_pow (X : GoldenField[X]) (by decide : 1 ≤ 7)) :
        X ∣ X^7).trans reverse_c
    have hp := dvd_scaled_argument (J := 1) jetTau (p := -reverseT.c) (by simpa only [pow_one, dvd_neg] using h)
    simpa only [forwardPoly, pow_one] using hp
  have hc : X ∣ forwardPoly (-reverseT.b) := by
    have h : X ∣ reverseT.b :=
      (by simpa only [pow_one] using (pow_dvd_pow (X : GoldenField[X]) (by decide : 1 ≤ 6)) :
        X ∣ X^6).trans reverse_b
    have hp := dvd_scaled_argument (J := 1) jetTau (p := -reverseT.b) (by simpa only [pow_one, dvd_neg] using h)
    simpa only [forwardPoly, pow_one] using hp
  exact transferSlope_formal jetTau hpow (by decide) hc hb forward_det_order forward_d_nonzero

theorem forwardJet_quadratic : ∃ R > 0, ∀ n,
    |PowerSeries.coeff n (PowerSeries.map goldenEmbPlus forwardJet)| ≤
      R^n*jetQuadraticWeight φ 389 n := by
  let w := PowerSeries.map goldenEmbPlus plusJet
  let z := PowerSeries.map goldenEmbPlus forwardJet0
  let W := jetQuadraticWeight φ 389
  obtain ⟨A, hA, ha⟩ := plusJet_geometric
  obtain ⟨B, hB, hb⟩ := forwardJet0_quadratic
  let R := max A B
  have hAR : A ≤ R := le_max_left _ _
  have hBR : B ≤ R := le_max_right _ _
  have hR : 0 < R := hA.trans_le hAR
  have hW1 (n : ℕ) : 1 ≤ W n := by
    apply Real.one_le_rpow Real.one_lt_goldenRatio.le
    positivity
  have hw (n : ℕ) : |PowerSeries.coeff n w| ≤ R^n*W n :=
    (ha n).trans ((pow_le_pow_left₀ hA.le hAR _).trans
      (le_mul_of_one_le_right (pow_nonneg hR.le _) (hW1 n)))
  have hz (n : ℕ) : |PowerSeries.coeff n z| ≤ R^n*W n :=
    (hb n).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB.le hBR _) ((hW1 n).trans' zero_le_one))
  have hw0 : PowerSeries.constantCoeff w = 0 := by
    change PowerSeries.constantCoeff (PowerSeries.map goldenEmbPlus plusJet) = 0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, plusJet, transferSlope_const, map_zero]
  have hd0 : PowerSeries.constantCoeff (1-plusJet*forwardJet0) ≠ 0 := by
    simp only [map_sub, map_one, map_mul, plusJet, transferSlope_const, zero_mul, sub_zero]
    exact one_ne_zero
  have h := jet_forward_changed_weight w z R W hR
    (fun n => zero_le_one.trans (hW1 n)) (by simp [W, jetQuadraticWeight])
    (jetQuadraticWeight_mul Real.one_lt_goldenRatio.le (by decide)) hw0 hw hz
  refine ⟨4*(2*R), by positivity, fun n => ?_⟩
  have he : PowerSeries.map goldenEmbPlus forwardJet = z*(1-w*z)⁻¹ := by
    simp only [forwardJet, map_mul, jet_map_inv goldenEmbPlus hd0, map_sub, map_one, z, w]
  rw [he]
  exact h n

end FibFrame.Packed
