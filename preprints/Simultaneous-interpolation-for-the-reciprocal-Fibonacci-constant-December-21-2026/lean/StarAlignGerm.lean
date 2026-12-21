module

public import StarAlignNonzero

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open Filter Metric
open scoped Topology PowerSeries

noncomputable section

namespace FibFrame.Packed

open Thin Gates

theorem star_jet_sample : ∀ᶠ n in atTop,
    jetEval positiveSeries (starQ^n) = (slope n : ℂ) := by
  obtain ⟨R,hR,hc⟩ := plusJet_geometric
  have hq : |goldenEmbPlus jetTau⁻¹| < 1 := plus_scale_small
  have hyt : Tendsto plusArg atTop (𝓝 0) := by
    rw [show plusArg = fun n => (goldenEmbPlus jetTau⁻¹)^n from funext plusArg_pow]
    exact tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq
  have hval : Tendsto (fun n => R*‖plusArg n‖) atTop (𝓝 0) := by
    simpa only [norm_zero,mul_zero] using (tendsto_const_nhds (x := R)).mul hyt.norm
  filter_upwards [hval.eventually_lt_const (by norm_num : (0:ℝ) < 1),plusJet_evaluates] with n hn he
  have hs : JetSummable (PowerSeries.map goldenEmbPlus plusJet) (plusArg n) := by
    refine jet_summable_of_geometric hR.le (M := 1) (fun i => ?_) hn
    simpa only [one_mul,Real.norm_eq_abs] using hc i
  have hsum := hs.of_norm.hasSum
  change HasSum (fun i => PowerSeries.coeff i (PowerSeries.map goldenEmbPlus plusJet)*plusArg n^i)
    (jetEval (PowerSeries.map goldenEmbPlus plusJet) (plusArg n)) at hsum
  rw [he] at hsum
  have hc' := (Complex.hasSum_ofReal.mpr hsum).tsum_eq
  have hi (i : ℕ) : ((PowerSeries.coeff i (PowerSeries.map goldenEmbPlus plusJet)*plusArg n^i : ℝ):ℂ) =
      PowerSeries.coeff i positiveSeries*(starQ^n)^i := by
    rw [Complex.ofReal_mul,Complex.ofReal_pow,starArg_eq]
    simp [positiveSeries,PowerSeries.coeff_map,plusComplex,jetComplex]
  simpa only [jetEval,hi] using hc'

theorem star_jet_analytic : AnalyticAt ℂ (jetEval positiveSeries) 0 := by
  obtain ⟨R,hR,hc⟩ := positiveSeries_geometric
  have hR' : 0 ≤ R := zero_le_one.trans hR
  let r : ℝ := (2*R)⁻¹
  have hr : 0 < r := inv_pos.mpr (by positivity)
  have hb : DifferentiableOn ℂ (jetEval positiveSeries) (ball 0 r) := by
    unfold jetEval
    apply Complex.differentiableOn_tsum_of_summable_norm
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ) < 1))
      (fun i => by fun_prop) isOpen_ball
    intro i y hy
    rw [norm_mul,norm_pow]
    have hm : R*‖y‖ ≤ 1/2 := by
      have h := mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hy).le hR'
      have hh : R*r = 1/2 := by dsimp [r]; field_simp
      rwa [hh] at h
    exact (mul_le_mul (hc i) le_rfl (pow_nonneg (norm_nonneg _) _) (pow_nonneg hR' _)).trans
      (by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hm _)
  exact (hb.analyticOnNhd isOpen_ball) 0 (by simpa using hr)

theorem star_jet_eventually_cross :
    ∀ᶠ y : ℂ in 𝓝 0, starB y = starA y * jetEval positiveSeries y := by
  have ha := (starA_differentiable.analyticOnNhd isOpen_ball) 0 (show (0:ℂ) ∈ ball 0 1 by simp)
  have hb := (starB_differentiable.analyticOnNhd isOpen_ball) 0 (show (0:ℂ) ∈ ball 0 1 by simp)
  apply (hb.frequently_eq_iff_eventually_eq (ha.fun_mul star_jet_analytic)).mp
  apply star_frequently_of_eventually
  filter_upwards [star_jet_sample,eventually_ge_atTop (2:ℕ)] with n h hn
  rw [h,star_sample_cross hn]

theorem starOrbit_tendsto : Tendsto starOrbit atTop (𝓝 0) := by
  change Tendsto (fun j => starX*starQ^j) atTop (𝓝 0)
  simpa only [mul_zero] using (tendsto_const_nhds (x := starX)).mul
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (starQ_le.trans_lt (by norm_num : (1/2:ℝ) < 1)))

theorem star_jet_orbit : ∀ᶠ j in atTop, starSlope (starOrbit j) = jetEval positiveSeries (starOrbit j) := by
  filter_upwards [starOrbit_tendsto.eventually star_jet_eventually_cross] with j h
  rw [starSlope,h,mul_div_cancel_left₀ _ (starA_orbit_ne j)]

end FibFrame.Packed
