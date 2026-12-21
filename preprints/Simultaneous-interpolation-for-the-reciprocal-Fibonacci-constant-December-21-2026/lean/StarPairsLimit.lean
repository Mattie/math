module

public import StarPairsFinite
public import Radius

@[expose] public section

set_option autoImplicit false
noncomputable section
open Finset Filter Topology FibonacciSpacing.Numeric
namespace FibFrame.Gates

theorem starPairs_count_limit :
    Tendsto (fun n => (starGridCount n:ℝ)/(n:ℝ)) atTop (𝓝 ((z:ℝ)/2)) := by
  have h (n : ℕ) : (starGridCount n:ℝ) = ∑ i ∈ band n true, starMoment 0 i := by
    rw [← starPairs_star_moment]
    simp only [pow_zero]
    simpa only [sum_const,nsmul_eq_mul,mul_one,card_range] using (starPairs_grid n (fun _ => 1)).symm
  simpa only [h] using starCount_limit

theorem starPairs_main_limit :
    Tendsto (fun n => starPairsMain n/(n:ℝ)^3) atTop
      (𝓝 ((z:ℝ)*(Wp:ℝ)-(FibonacciSpacing.Numeric.pos 3:ℝ)/6-(z:ℝ)^3/12)) := by
  have hA : Tendsto (fun n => (∑ i ∈ band n true, radial i)/(n:ℝ)^2) atTop (𝓝 (Wp:ℝ)) :=
    band_linear_lim true
  have hQ : Tendsto (fun n => (∑ i ∈ band n true, radial i^2)/(n:ℝ)^3) atTop
      (𝓝 ((FibonacciSpacing.Numeric.pos 3:ℝ)/3)) := band_square_lim true
  have hS : Tendsto (fun n => (∑ i ∈ starBand n, radial i)/(n:ℝ)^2) atTop (𝓝 ((z:ℝ)^2/4)) := by
    simpa only [← starPairs_star_moment,pow_one] using starLinear_limit
  have hT : Tendsto (fun n => (∑ i ∈ starBand n, radial i^2)/(n:ℝ)^3) atTop
      (𝓝 ((z:ℝ)^3/6)) := by
    convert starMoment_limit (k := 2) (by decide) using 1
    · simp_rw [starPairs_star_moment]
    · norm_num
  have h := (((starPairs_count_limit.mul hA).const_mul 2).sub (hQ.const_mul (1/2:ℝ))).sub
    (starPairs_count_limit.mul hS) |>.add (hT.const_mul (1/4:ℝ))
  have hC : 2*((z:ℝ)/2*(Wp:ℝ))-(1/2:ℝ)*((FibonacciSpacing.Numeric.pos 3:ℝ)/3)-
      (z:ℝ)/2*((z:ℝ)^2/4)+(1/4:ℝ)*((z:ℝ)^3/6) =
        (z:ℝ)*(Wp:ℝ)-(FibonacciSpacing.Numeric.pos 3:ℝ)/6-(z:ℝ)^3/12 := by ring
  rw [hC] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold starPairsMain
  field_simp

theorem starPairs_error_limit (h : StarWide) :
    Tendsto (fun n => (mixedMin n-starPairsMain n)/(n:ℝ)^3) atTop (𝓝 0) := by
  have hu := ((band_card_lim true).mul ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).pow 2)).const_mul (1/2:ℝ)
  simp only [ite_true,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hu
  have hBound : Tendsto (fun n => (((band n true).card:ℝ)/2)/(n:ℝ)^3) atTop (𝓝 0) := by
    refine hu.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBound
    (Eventually.of_forall (fun n => div_nonneg (starPairs_error_bound h n).1 (by positivity)))
    (Eventually.of_forall (fun n => div_le_div_of_nonneg_right (starPairs_error_bound h n).2 (by positivity)))

theorem mixedMin_limit (h : StarWide) :
    Tendsto (fun n : ℕ => mixedMin n/(n:ℝ)^3) atTop
      (𝓝 ((z:ℝ)*(Wp:ℝ)-(FibonacciSpacing.Numeric.pos 3:ℝ)/6-(z:ℝ)^3/12)) := by
  have ht := starPairs_main_limit.add (starPairs_error_limit h)
  simp only [add_zero] at ht
  refine ht.congr' (Eventually.of_forall (fun n => ?_))
  rw [← add_div]
  congr 1
  ring

end FibFrame.Gates
