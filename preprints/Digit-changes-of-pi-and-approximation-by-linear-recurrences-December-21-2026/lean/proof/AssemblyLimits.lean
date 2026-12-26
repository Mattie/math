import AssemblyShift

/-! Limits after passing to the large-radius determinant comparison. -/
namespace PiClose.Run
open PiMixedExponents Real Filter Finset
open scoped Topology
noncomputable section
variable {a d D : ℝ}

theorem maxU_lim :
    Tendsto maxU (large a d D) (𝓝 1) := by
  unfold maxU
  simpa only [exp_zero] using ((t_top (a:=a) (d:=d) (D:=D)).const_div_atTop D).rexp

theorem N_lim : Tendsto N (large a d D) (𝓝 1) := by
  have hl : Tendsto (fun r => exp (-(D/r.t))) (large a d D) (𝓝 1) := by
    simpa using ((t_top.const_div_atTop D).neg.rexp)
  have h : ∀ᶠ r in large a d D, exp (-(D/r.t)) ≤ r.N ∧ r.N ≤ r.maxU := by
    filter_upwards [m_pos] with r hm
    apply mean_bounds hm
    intro i
    have h0 : 0 ≤ log (r.W.u i:ℝ) := log_nonneg (by exact_mod_cast r.W.one_le_u i)
    have h1 := (r.W.log_le i).trans
      (div_le_div_of_nonneg_right (r.x.bounded i).2.2.2 r.t_nonneg)
    have h2 := div_nonneg (r.x.bounded i).1 r.t_nonneg
    have h3 := div_le_div_of_nonneg_right (r.x.bounded i).2.1 r.t_nonneg
    change log (r.W.u i:ℝ) ≤ D/r.t at h1
    unfold maxU
    rw [exp_le_exp, exp_le_exp]
    constructor <;> linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl maxU_lim
    (h.mono fun _ h => h.1) (h.mono fun _ h => h.2)

theorem log_K_div_M (ha : 0 < a) (hd : 0 < d) :
    Tendsto (fun r => log r.K / r.M) (large a d D) (𝓝 0) := by
  have h := (log_K_div_k (D:=D) ha hd).mul k_div
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [(k_top hd).eventually (eventually_gt_atTop 0)] with r hp
  exact div_mul_div_cancel₀ hp.ne'

theorem S_div_M (hd : 0 < d) :
    Tendsto (fun r => r.S / r.M) (large a d D) (𝓝 0) := by
  have h := (S_div_k (a:=a) (D:=D) hd).mul k_div
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [(k_top hd).eventually (eventually_gt_atTop 0)] with r hp
  exact div_mul_div_cancel₀ hp.ne'

theorem B_lim (ha : 0 < a) (hd : 0 < d) :
    Tendsto B (large a d D) (𝓝 1) := by
  unfold B logB
  simpa only [neg_div,neg_zero,exp_zero] using
    ((log_K_div_M (D:=D) ha hd).neg.rexp)

theorem A_lim (ha : 0 < a) (ha' : a < 1/2) (hd : 0 < d) :
    Tendsto A (large a d D) (𝓝 1) := by
  have ht : Tendsto (fun r => mean r.x.l / r.t) (large a d D) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (t_top.const_div_atTop D) ?_ ?_
    · filter_upwards [m_pos] with r hm
      have hh := mean_bounds hm (fun i => And.intro (r.x.bounded i).1 (r.x.bounded i).2.1)
      exact div_nonneg hh.1 r.t_nonneg
    filter_upwards [m_pos] with r hm
    have hh := mean_bounds hm (fun i => And.intro (r.x.bounded i).1 (r.x.bounded i).2.1)
    exact div_le_div_of_nonneg_right hh.2 r.t_nonneg
  have hc := (log_ratio_lim (D:=D) ha ha' hd).div_atTop M_top
  have h := (ht.add (((log_K_div_M ha hd).sub (S_div_M hd)).add hc)).rexp
  unfold A logA
  simpa only [sub_div,add_div,sub_zero,add_zero,exp_zero] using h

theorem M_ratio :
    Tendsto (fun r => r.M / (r.M+2)) (large a d D) (𝓝 1) := by
  have h := (M_top (a:=a) (d:=d) (D:=D)).const_div_atTop 2
  have e := (h.const_add 1).inv₀ (by norm_num)
  rw [add_zero,inv_one] at e
  apply e.congr'
  filter_upwards [m_pos] with r hm
  have hp := r.M_pos hm
  field_simp

theorem log_KR_div_M (ha : 0 < a) (hd : 0 < d) :
    Tendsto (fun r => log (8*r.K*r.R) / r.M) (large a d D) (𝓝 0) := by
  have hl := (log_k_div (a:=a) (D:=D) hd).mul k_div
  have h := (((M_top.const_div_atTop (log 8)).add hl).add
    (S_div_M hd)).sub (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp M_top)
  rw [zero_mul,add_zero,add_zero,sub_zero] at h
  apply h.congr'
  filter_upwards [m_pos,(S_top hd).eventually (eventually_gt_atTop 0)] with r hm hs
  have hp := r.k_pos hs
  have hK := r.K_pos ha
  change log 8/r.M + log r.k/r.k * (r.k/r.M) + r.S/r.M - log r.M/r.M = _
  rw [log_mul (by positivity) (r.R_pos ha hs hm).ne',
    log_mul (by norm_num) hK.ne', r.log_R ha hs hm, div_mul_div_cancel₀ hp.ne']
  ring

#print axioms A_lim
#print axioms log_KR_div_M
end
end PiClose.Run
