module

public import StarPriceTransfer

@[expose] public section

open Polynomial Finset Filter Topology Thin

namespace FibFrame.Gates
open Packed

theorem star_germ_bounded (w : ℕ → ℂ) (hw : StarGerm w) :
    ∀ᶠ j : ℕ in atTop, ‖w j‖ ≤ 2 := by
  obtain ⟨R,hR,hcoef⟩ := positiveSeries_geometric
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hsmall : Tendsto (fun j => R*‖starGateY j‖) atTop (𝓝 0) := by
    simpa only [norm_zero,mul_zero] using starGateY_tendsto.norm.const_mul R
  filter_upwards [hw,hsmall.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with j hj hy
  rw [hj]
  have he := jetEval_sub_trunc_tail (w := positiveSeries) 0 hR0 hcoef hy.le
  simpa only [PowerSeries.trunc_zero',eval_zero,sub_zero,pow_zero,mul_one,positiveSeries,positiveJetValue] using he

theorem star_scalar_eventual (w : ℕ → ℂ) (ht : StarTransfer w) (hw : StarGerm w) :
    ∃ C ≥ 0, ∀ᶠ j : ℕ in atTop,
      ‖starScalar w j‖ ≤ C*Real.exp (-100*jetPhiLog*(2*(j:ℝ)+1)) := by
  obtain ⟨p,hp⟩ := det_reverse_trailing
  let d₀ := plusComplex (reverseT.d.coeff 0)
  have hd₀ : d₀ ≠ 0 := (map_ne_zero plusComplex).mpr reverse_d
  let δ := ‖d₀‖
  have hδ : 0 < δ := norm_pos_iff.mpr hd₀
  let P := ‖p.eval₂ plusComplex 0‖+1
  have hP : 0 ≤ P := by positivity
  have hb0 : reverseT.b.coeff 0 = 0 := X_pow_dvd_iff.mp reverse_b 0 (by decide)
  have hB : Tendsto (fun j => ‖(starReverseAt j).b‖) atTop (𝓝 0) := by
    have h := (reverseT.b.continuous_eval₂ plusComplex).continuousAt.tendsto.comp starGateY_tendsto
    simpa only [starReverseAt,Block.map,coe_eval₂RingHom,eval₂_at_zero,Function.comp_apply,hb0,map_zero,norm_zero] using h.norm
  have hD : Tendsto (fun j => ‖(starReverseAt j).d‖) atTop (𝓝 δ) := by
    have h := (reverseT.d.continuous_eval₂ plusComplex).continuousAt.tendsto.comp starGateY_tendsto
    simpa only [starReverseAt,Block.map,coe_eval₂RingHom,eval₂_at_zero,Function.comp_apply,δ,d₀] using h.norm
  have hPlim : Tendsto (fun j => ‖p.eval₂ plusComplex (starGateY j)‖)
      atTop (𝓝 ‖p.eval₂ plusComplex 0‖) :=
    ((p.continuous_eval₂ plusComplex).continuousAt.tendsto.comp starGateY_tendsto).norm
  have hwp : ∀ᶠ j : ℕ in atTop, ‖w (j+1)‖ ≤ 2 := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (star_germ_bounded w hw)
    filter_upwards [eventually_ge_atTop N] with j hj
    exact hN (j+1) (by omega)
  refine ⟨P/(δ/2),by positivity,?_⟩
  filter_upwards [hB.eventually (gt_mem_nhds (by linarith : 0 < δ/8)),
    hD.eventually (lt_mem_nhds (by linarith : 3*δ/4 < δ)),
    hPlim.eventually (gt_mem_nhds (show ‖p.eval₂ plusComplex 0‖ < P by dsimp [P]; linarith)), hwp] with j hb hd hp' hwp'
  let M := starReverseAt j
  have hden : δ/2 ≤ ‖M.d-M.b*w (j+1)‖ := by
    have hnorm : ‖M.b*w (j+1)‖ ≤ δ/4 := by
      rw [norm_mul]
      have hb' : ‖M.b‖ ≤ δ/8 := hb.le
      have hmul := mul_le_mul hb' hwp' (norm_nonneg _) (by linarith : 0 ≤ δ/8)
      linarith only [hmul]
    have hh := norm_sub_norm_le M.d (M.b*w (j+1))
    change 3*δ/4 < ‖M.d‖ at hd
    linarith only [hh,hd,hnorm]
  have hdet : ‖M.det‖ ≤ P*‖starGateY j‖^389 := by
    have he : M.det = (starGateY j)^389*p.eval₂ plusComplex (starGateY j) := by
      change (reverseT.map (eval₂RingHom plusComplex (starGateY j))).det = _
      rw [← Block.map_det,hp,map_mul,map_pow,coe_eval₂RingHom,eval₂_X]
    rw [he,norm_mul,norm_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right hp'.le (pow_nonneg (norm_nonneg _) _)
  have hscalar : ‖M.a+M.b*w j‖ ≤ (P/(δ/2))*‖starGateY j‖^389 := by
    have ht' := congrArg norm (star_direction_det w ht j)
    change ‖(M.a+M.b*w j)*(M.d-M.b*w (j+1))‖ = ‖M.det‖ at ht'
    rw [norm_mul] at ht'
    have h : ‖M.a+M.b*w j‖ ≤ (P*‖starGateY j‖^389)/(δ/2) := by
      apply (le_div_iff₀ (by positivity : 0 < δ/2)).mpr
      exact (mul_le_mul_of_nonneg_left hden (norm_nonneg _)).trans (ht'.trans_le hdet)
    exact h.trans_eq (by ring)
  rw [starScalar,norm_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_left hscalar (pow_nonneg (norm_nonneg _) _)).trans_eq ?_
  rw [starGateArg_norm,starGateY_norm,← Real.exp_natCast_mul,← Real.exp_natCast_mul]
  rw [show (Real.exp ((289:ℕ)*(jetPhiLog*(2*((j+1:ℕ):ℝ)-1)))) *
      ((P/(δ/2))*Real.exp ((389:ℕ)*(-jetPhiLog*(2*(j:ℝ)+1)))) =
      (P/(δ/2))*(Real.exp ((289:ℕ)*(jetPhiLog*(2*((j+1:ℕ):ℝ)-1))) *
        Real.exp ((389:ℕ)*(-jetPhiLog*(2*(j:ℝ)+1)))) by ring]
  rw [← Real.exp_add]
  congr 2
  push_cast
  ring

theorem star_scalar_bound (w : ℕ → ℂ) (ht : StarTransfer w) (hw : StarGerm w) :
    ∃ M ≥ 1, ∀ j : ℕ, ‖starScalar w j‖ ≤ M*Real.exp (-100*jetPhiLog*(2*(j:ℝ)+1)) := by
  obtain ⟨C,hC,h⟩ := star_scalar_eventual w ht hw
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let c (j : ℕ) := ‖starScalar w j‖*Real.exp (100*jetPhiLog*(2*(j:ℝ)+1))
  let S := ∑ j ∈ range N, c j
  let M := max 1 (max C S)
  have hC' : C ≤ M := (le_max_left ..).trans (le_max_right ..)
  have hS : S ≤ M := (le_max_right ..).trans (le_max_right ..)
  refine ⟨M,le_max_left ..,fun j => ?_⟩
  by_cases hj : N ≤ j
  · exact (hN j hj).trans (mul_le_mul_of_nonneg_right hC' (Real.exp_pos _).le)
  · have he : c j ≤ M := (single_le_sum (f := c)
      (fun k _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
      (mem_range.mpr (lt_of_not_ge hj))).trans hS
    dsimp [c] at he
    rw [show Real.exp (-100*jetPhiLog*(2*(j:ℝ)+1)) =
      (Real.exp (100*jetPhiLog*(2*(j:ℝ)+1)))⁻¹ by rw [← Real.exp_neg]; congr 1; ring,← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.exp_pos _)).mpr he

end FibFrame.Gates
