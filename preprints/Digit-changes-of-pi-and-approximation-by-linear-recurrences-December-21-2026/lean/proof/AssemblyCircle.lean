import AssemblyScales

/-! The radius after the rounding of K and κ. -/
namespace PiClose.Run
open Real Filter Finset
open scoped Topology
noncomputable section
variable {a d D : ℝ}

theorem S_div_k (hd : 0 < d) :
    Tendsto (fun r => r.S / r.k) (large a d D) (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun r => 1 - 1/r.k) (large a d D) (𝓝 1) by
      simpa using ((k_top hd).const_div_atTop 1).const_sub 1) tendsto_const_nhds ?_ ?_
  · filter_upwards [(k_top hd).eventually (eventually_gt_atTop 0)] with r hr
    rw [sub_le_iff_le_add, ← add_div,le_div_iff₀ hr]
    simpa [S,k] using r.W.κ_lt.le
  filter_upwards [(k_top hd).eventually (eventually_gt_atTop 0)] with r hr
  exact (div_le_one hr).2 r.W.κ_ge

theorem K_large (ha : 0 < a) (hd : 0 < d) :
    ∀ᶠ r in large a d D, 2 ≤ exp (a*r.S) :=
  (tendsto_exp_atTop.comp ((S_top hd).const_mul_atTop ha)).eventually (eventually_ge_atTop 2)

theorem log_K_div_k (ha : 0 < a) (hd : 0 < d) :
    Tendsto (fun r => log r.K / r.k) (large a d D) (𝓝 a) := by
  have h : Tendsto (fun r => a * (r.S/r.k)) (large a d D) (𝓝 a) := by
    simpa using (S_div_k hd).const_mul a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun r => a*(r.S/r.k) - log 2/r.k) (large a d D) (𝓝 a) by
      simpa using h.sub ((k_top hd).const_div_atTop (log 2))) h ?_ ?_
  · filter_upwards [K_large ha hd] with r hr
    rw [← mul_div_assoc,← sub_div]
    exact div_le_div_of_nonneg_right (r.W.log_K_ge hr) (Nat.cast_nonneg _)
  exact Eventually.of_forall fun r => by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (r.W.log_K_le ha.le) (Nat.cast_nonneg _)

variable (r : Run a d D)
theorem K_pos (ha : 0 < a) : 0 < r.K := Nat.cast_pos.mpr (r.W.K_pos ha.le)
theorem k_pos (hS : 0 < r.S) : 0 < r.k := Nat.cast_pos.mpr (r.W.κ_pos hS)
theorem w_pos (ha : 0 < a) (hS : 0 < r.S) : 0 < r.w :=
  Rat.cast_pos.mpr (r.W.w₀_pos ha.le hS)
theorem R_pos (ha : 0 < a) (hS : 0 < r.S) (hm : 0 < r.m) : 0 < r.R :=
  div_pos (r.w_pos ha hS) (r.M_pos hm)

theorem log_R (ha : 0 < a) (hS : 0 < r.S) (hm : 0 < r.m) :
    log r.R = log r.k + r.S - log r.K - log r.M := by
  have e : r.w = r.k * exp r.S / r.K := by
    unfold w MixedWeights.w₀ S k K
    push_cast
    rw [r.W.U_real]
  have h := r.k_pos hS
  have h' := r.K_pos ha
  rw [R,log_div (r.w_pos ha hS).ne' (r.M_pos hm).ne',e,
    log_div (by positivity) h'.ne',log_mul h.ne' (exp_ne_zero _),log_exp]

theorem C_eq (ha : 0 < a) (hS : 0 < r.S) (hm : 0 < r.m) :
    r.C = log r.k + r.S - log r.K - log r.M - (log 16 + log r.K) := by
  have hK := r.K_pos ha
  rw [C,log_div (r.R_pos ha hS hm).ne' (by positivity),r.log_R ha hS hm,
    log_mul (by norm_num) hK.ne']

theorem cRatio_lim (ha : 0 < a) (hd : 0 < d) :
    Tendsto cRatio (large a d D) (𝓝 (1-2*a)) := by
  have hK : Tendsto (fun r => log r.K / r.k) (large a d D) (𝓝 a) := log_K_div_k ha hd
  have h := ((((log_k_div hd).add (S_div_k hd)).sub hK).sub (log_M_div_k hd)).sub
    (((k_top hd).const_div_atTop (log 16)).add hK)
  rw [show (0:ℝ)+1-a-0-(0+a)=1-2*a by ring] at h
  apply h.congr'
  filter_upwards [m_pos,(S_top hd).eventually (eventually_gt_atTop 0)] with r hm hs
  rw [cRatio,r.C_eq ha hs hm]
  ring

theorem C_top (ha : 0 < a) (ha' : a < 1/2) (hd : 0 < d) :
    Tendsto C (large a d D) atTop := by
  apply ((k_top hd).atTop_mul_pos (show 0 < 1-2*a by linarith) (cRatio_lim ha hd)).congr'
  filter_upwards [(k_top hd).eventually (eventually_gt_atTop 0)] with r h
  exact mul_div_cancel₀ _ h.ne'

theorem radius_large (ha : 0 < a) (ha' : a < 1/2) (hd : 0 < d) :
    ∀ᶠ r in large a d D, 32*r.K ≤ r.R := by
  filter_upwards [(C_top ha ha' hd).eventually (eventually_ge_atTop (log 2)),
    (S_top hd).eventually (eventually_gt_atTop 0),m_pos] with r h hs hm
  have hK := r.K_pos ha
  have hR := r.R_pos ha hs hm
  have he : (2:ℝ) ≤ r.R/(16*r.K) :=
    (log_le_log_iff (by norm_num) (by positivity)).mp h
  linarith [(le_div_iff₀ (by positivity : 0 < 16*r.K)).mp he]

#print axioms radius_large
end
end PiClose.Run
