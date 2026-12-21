module

public import Slope
public import JetTransferRate

@[expose] public section

open Filter Polynomial
open scoped PowerSeries Topology goldenRatio

namespace FibFrame.Packed

open Thin

noncomputable def jetTau : GoldenField := -goldenAlpha^2

noncomputable def plusJet : GoldenField⟦X⟧ :=
  transferSlope jetTau⁻¹ reverseT.a reverseT.b reverseT.c reverseT.d

noncomputable def minusJet : GoldenField⟦X⟧ :=
  transferSlope jetTau T.a T.b T.c T.d

noncomputable def plusArg (n : ℕ) : ℝ := goldenEmbPlus ((goldenX n)⁻¹)
noncomputable def minusArg (n : ℕ) : ℝ := goldenEmbMinus (goldenX n)

theorem plusArg_pow (n : ℕ) : plusArg n = (goldenEmbPlus jetTau⁻¹)^n := by
  rw [plusArg, goldenX, jetTau, ← inv_pow, map_pow]

theorem minusArg_pow (n : ℕ) : minusArg n = (goldenEmbMinus jetTau)^n := by
  simp [minusArg, goldenX, jetTau]

theorem plus_scale_small : |goldenEmbPlus jetTau⁻¹| < 1 := by
  rw [jetTau, map_inv₀, map_neg, map_pow, goldenEmbPlus_alpha,
    abs_inv, abs_neg, abs_of_nonneg (sq_nonneg φ)]
  apply inv_lt_one_of_one_lt₀
  nlinarith [Real.one_lt_goldenRatio]

theorem minus_scale_small : |goldenEmbMinus jetTau| < 1 := by
  rw [jetTau, map_neg, map_pow, goldenEmbMinus_alpha, abs_neg, abs_of_nonneg (sq_nonneg ψ)]
  have hh : |ψ| < 1 := abs_lt.mpr ⟨Real.neg_one_lt_goldenConj, Real.goldenConj_neg.trans zero_lt_one⟩
  rw [← sq_abs]
  nlinarith [abs_nonneg ψ]

theorem plus_scale_large : |goldenEmbMinus jetTau⁻¹| = φ^2 := by
  rw [jetTau, map_inv₀, map_neg, map_pow, goldenEmbMinus_alpha,
    abs_inv, abs_neg, abs_of_nonneg (sq_nonneg ψ)]
  have h : φ^2*ψ^2 = 1 := by rw [← mul_pow, Real.goldenRatio_mul_goldenConj]; norm_num
  have hψ : ψ^2 ≠ 0 := pow_ne_zero _ Real.goldenConj_neg.ne
  apply mul_right_cancel₀ hψ
  rw [inv_mul_cancel₀ hψ, h]

theorem minus_scale_large : |goldenEmbPlus jetTau| = φ^2 := by
  rw [jetTau, map_neg, map_pow, goldenEmbPlus_alpha, abs_neg, abs_of_nonneg (sq_nonneg φ)]

theorem plusJet_geometric : ∃ R > 0, ∀ n,
    |PowerSeries.coeff n (PowerSeries.map goldenEmbPlus plusJet)| ≤ R^n :=
  transferSlope_geometric_mapped goldenEmbPlus jetTau⁻¹ reverseT.a reverseT.b reverseT.c reverseT.d
    389 plus_scale_small det_reverse_trailing reverse_d

theorem minusJet_geometric : ∃ R > 0, ∀ n,
    |PowerSeries.coeff n (PowerSeries.map goldenEmbMinus minusJet)| ≤ R^n :=
  transferSlope_geometric_mapped goldenEmbMinus jetTau T.a T.b T.c T.d 389
    minus_scale_small det_trailing trailing_d

theorem plusJet_other_quadratic : ∃ R > 0, ∀ n,
    |PowerSeries.coeff n (PowerSeries.map goldenEmbMinus plusJet)| ≤
      R^n * jetQuadraticWeight φ 389 n :=
  transferSlope_quadratic_mapped goldenEmbMinus φ jetTau⁻¹
    reverseT.a reverseT.b reverseT.c reverseT.d 389 Real.one_lt_goldenRatio
    (by decide) plus_scale_large det_reverse_trailing reverse_d

theorem minusJet_other_quadratic : ∃ R > 0, ∀ n,
    |PowerSeries.coeff n (PowerSeries.map goldenEmbPlus minusJet)| ≤
      R^n * jetQuadraticWeight φ 389 n :=
  transferSlope_quadratic_mapped goldenEmbPlus φ jetTau T.a T.b T.c T.d 389
    Real.one_lt_goldenRatio (by decide) minus_scale_large det_trailing trailing_d

theorem plusJet_evaluates : ∀ᶠ n in atTop,
    jetEval (PowerSeries.map goldenEmbPlus plusJet) (plusArg n) = slope n := by
  have hy : Tendsto plusArg atTop (𝓝 0) := by
    rw [show plusArg = fun n => (goldenEmbPlus jetTau⁻¹)^n from funext plusArg_pow]
    exact tendsto_pow_atTop_nhds_zero_of_abs_lt_one plus_scale_small
  have hs (n : ℕ) : plusArg (n+1) = goldenEmbPlus jetTau⁻¹*plusArg n := by
    rw [plusArg_pow, plusArg_pow, pow_succ']
  have hb : X ∣ reverseT.b :=
    (by simpa only [pow_one] using (pow_dvd_pow (X : GoldenField[X]) (by decide : 1 ≤ 6)) :
      X ∣ X^6).trans reverse_b
  have hc : X ∣ reverseT.c :=
    (by simpa only [pow_one] using (pow_dvd_pow (X : GoldenField[X]) (by decide : 1 ≤ 7)) :
      X ∣ X^7).trans reverse_c
  refine transferSlope_matches_mapped goldenEmbPlus jetTau⁻¹
    reverseT.a reverseT.b reverseT.c reverseT.d 389 plusArg slope
    plus_scale_small hy hs (by decide) hb hc det_reverse_trailing reverse_d ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have h := (plus_step n hn).2
  have he (p : GoldenField[X]) :
      (p.map goldenEmbPlus).eval (plusArg n) = goldenEmbPlus (p.eval (goldenX n)⁻¹) :=
    Polynomial.eval_map_apply (p := p) goldenEmbPlus (goldenX n)⁻¹
  refine ⟨slope_bound n hn, ?_⟩
  simp only [he]
  simpa [evalAt, atX, Block.map] using h

theorem minusJet_evaluates : ∀ᶠ n in atTop,
    jetEval (PowerSeries.map goldenEmbMinus minusJet) (minusArg n) = slope n := by
  have hy : Tendsto minusArg atTop (𝓝 0) := by
    rw [show minusArg = fun n => (goldenEmbMinus jetTau)^n from funext minusArg_pow]
    exact tendsto_pow_atTop_nhds_zero_of_abs_lt_one minus_scale_small
  have hs (n : ℕ) : minusArg (n+1) = goldenEmbMinus jetTau*minusArg n := by
    rw [minusArg_pow, minusArg_pow, pow_succ']
  have hb : X ∣ T.b :=
    (by simpa only [pow_one] using (pow_dvd_pow (X : GoldenField[X]) (by decide : 1 ≤ 6)) :
      X ∣ X^6).trans trailing_b
  have hc : X ∣ T.c :=
    (by simpa only [pow_one] using (pow_dvd_pow (X : GoldenField[X]) (by decide : 1 ≤ 7)) :
      X ∣ X^7).trans trailing_c
  refine transferSlope_matches_mapped goldenEmbMinus jetTau T.a T.b T.c T.d 389 minusArg slope
    minus_scale_small hy hs (by decide) hb hc det_trailing trailing_d ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have h := (minus_step n hn).2
  have he (p : GoldenField[X]) :
      (p.map goldenEmbMinus).eval (minusArg n) = goldenEmbMinus (p.eval (goldenX n)) :=
    Polynomial.eval_map_apply (p := p) goldenEmbMinus (goldenX n)
  refine ⟨slope_bound n hn, ?_⟩
  simp only [he]
  simpa [evalAt, atX, Block.map] using h

end FibFrame.Packed
