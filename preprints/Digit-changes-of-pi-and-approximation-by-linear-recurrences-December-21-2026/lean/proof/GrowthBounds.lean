import GrowthInterpolation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Real
open scoped Topology

namespace PiClose.Run

noncomputable section

variable {a d D : ℝ} (r : Run a d D)

def growthAo : ℝ := 3 * log (r.M+1) / r.M

def growthAfLog : ℝ := 3 * log (r.M+1) / (r.M+1)

def growthAf : ℝ := exp r.growthAfLog

def growthL : ℝ := (log r.K - r.S) / r.M

def growthLambdaOrd : ℝ := exp r.growthL

def growthLambda (w : ℚ) : ℝ :=
  exp ((log r.K - r.S + log ((w : ℝ) / r.k)) / (r.M+1))

def growthBi (i : Fin r.m) : ℝ := log (r.growthLambdaOrd * (r.W.u i : ℝ))

def growthDegree (E : ℝ) : ℝ :=
  (1 + r.M * r.growthLambdaOrd * (1+E) +
    (r.M+1) * r.growthAf * (r.growthLambda r.W.w₀ - r.growthLambda r.W.κ)) / (r.M+2)

def growthLogRoot : ℝ := log (r.M+1) / r.t

def growthResidual : ℝ := D/r.t + (3 * exp 1 * (2*D+1)) * r.growthLogRoot

theorem growth_cOrd : r.W.cOrd = exp r.growthAo * r.growthLambdaOrd := by
  rw [MixedWeights.cOrd, growthLambdaOrd, ← exp_add]
  congr 1
  unfold growthAo growthL M K S MixedWeights.cOrdLog
  rw [← add_div]
  ring

theorem growth_cFull (w : ℚ) : r.W.cFull w = r.growthAf * r.growthLambda w := by
  rw [MixedWeights.cFull, growthAf, growthLambda, ← exp_add]
  congr 1
  unfold growthAfLog M K S k MixedWeights.cFullLog
  rw [← add_div]
  ring

theorem growth_lambda_end (ha : 0 ≤ a) (hS : 0 < r.S) :
    r.growthLambda r.W.w₀ = 1 := by
  unfold growthLambda
  rw [show log ((r.W.w₀ : ℝ) / r.k) = r.S - log r.K from r.W.log_w₀_div_κ ha hS]
  rw [show log r.K-r.S+(r.S-log r.K) = 0 by ring, zero_div, exp_zero]

private theorem growth_logRoot_tendsto :
    Tendsto (growthLogRoot : Run a d D → ℝ) (large a d D) (𝓝 0) := by
  have hs := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).tendsto_div_nhds_zero.comp
    (M_top (a := a) (d := d) (D := D))
  have ht : Tendsto (fun r : Run a d D => (log 2 + log r.M) / r.t) (large a d D) (𝓝 0) := by
    simp only [Function.comp_def, ← sqrt_eq_rpow] at hs
    simpa only [add_div, add_zero, t] using
      ((t_top (a := a) (d := d) (D := D)).const_div_atTop (log 2)).add hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall fun r => div_nonneg (log_nonneg (by linarith [r.M_nonneg])) r.t_nonneg
  · filter_upwards [(M_top (a:=a) (d:=d) (D:=D)).eventually (eventually_ge_atTop 1)] with r hr
    apply div_le_div_of_nonneg_right _ r.t_nonneg
    rw [← log_mul (by norm_num) (by linarith : r.M ≠ 0)]
    exact log_le_log (by linarith) (by linarith)

private theorem growthResidual_tendsto :
    Tendsto (growthResidual : Run a d D → ℝ) (large a d D) (𝓝 0) := by
  change Tendsto (fun r : Run a d D => D/r.t + (3 * exp 1 * (2*D+1)) * r.growthLogRoot) _ _
  simpa only [mul_zero, add_zero] using
    ((t_top (a:=a) (d:=d) (D:=D)).const_div_atTop D).add
      ((growth_logRoot_tendsto (a:=a) (d:=d) (D:=D)).const_mul (3 * exp 1 * (2*D+1)))

private theorem growthAfLog_tendsto :
    Tendsto (growthAfLog : Run a d D → ℝ) (large a d D) (𝓝 0) := by
  have hz := ((growth_logRoot_tendsto (a:=a) (d:=d) (D:=D)).const_mul 3).mul
    (sqrt_div (a:=a) (d:=d) (D:=D))
  have ht : Tendsto (growthAo : Run a d D → ℝ) (large a d D) (𝓝 0) := by
    apply (by simpa only [mul_zero, zero_mul] using hz :
      Tendsto (fun r : Run a d D => (3*r.growthLogRoot)*(r.t/r.M)) (large a d D) (𝓝 0)).congr'
    filter_upwards [m_pos (a:=a) (d:=d) (D:=D)] with r hm
    unfold growthAo growthLogRoot
    field_simp [(r.t_pos hm).ne', (r.M_pos hm).ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall fun r =>
      div_nonneg (mul_nonneg (by norm_num) (log_nonneg (by linarith [r.M_nonneg]))) (by linarith [r.M_nonneg])
  · filter_upwards [m_pos (a:=a) (d:=d) (D:=D)] with r hm
    exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (log_nonneg (by linarith [r.M_nonneg])))
      (r.M_pos hm) (by linarith)

private theorem growth_log_parameters (ha : 0 < a) (ha' : a < 1) (hD : 0 < D)
    (hm : 0 < r.m) :
    -(D/r.t) ≤ r.growthL ∧ r.growthL ≤ 0 ∧ ∀ i, |r.growthBi i| ≤ D/r.t := by
  have ht := r.t_pos hm
  have hM := r.M_pos hm
  have hS := r.W.S_nonneg
  have hSbound : r.S ≤ D*r.t := (r.W.S_bounds hm).2
  have hK1 : (1 : ℝ) ≤ r.K := by
    change (1 : ℝ) ≤ (r.W.K : ℝ)
    exact_mod_cast (r.W.K_pos ha.le : 1 ≤ r.W.K)
  have hKlo : 0 ≤ log r.K := log_nonneg hK1
  have hKup : log r.K ≤ a*r.S := r.W.log_K_le ha.le
  have hLo : -(D/r.t) ≤ r.growthL := by
    apply (le_div_iff₀ hM).2
    have heq : -(D/r.t) * r.M = -(D*r.t) := by
      rw [← r.t_sq]
      field_simp
    rw [heq]
    linarith
  have hUp : r.growthL ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by
    nlinarith [mul_nonneg (sub_nonneg.2 ha'.le) hS]) hM.le
  refine ⟨hLo, hUp, fun i => ?_⟩
  have hui : 0 < (r.W.u i : ℝ) := by exact_mod_cast r.W.u_pos i
  have hul : 0 ≤ log (r.W.u i : ℝ) := log_nonneg (by exact_mod_cast r.W.one_le_u i)
  have huu := (r.W.log_le i).trans (div_le_div_of_nonneg_right (r.x.bounded i).2.2.2 ht.le)
  change log (r.W.u i : ℝ) ≤ D / r.t at huu
  rw [growthBi, growthLambdaOrd, log_mul (exp_ne_zero _) hui.ne', log_exp, abs_le]
  exact ⟨by linarith, by linarith⟩

private theorem growth_lambda_bounds (hS : 0 < r.S) (hL : r.growthL ≤ 0) (hm : 0 < r.m) :
    r.growthLambdaOrd ≤ r.growthLambda r.W.κ ∧ r.growthLambda r.W.κ ≤ 1 := by
  have hk : r.k ≠ 0 := by
    change (r.W.κ : ℝ) ≠ 0
    exact_mod_cast (r.W.κ_pos hS).ne'
  have hM := r.M_pos hm
  have hnum : log r.K - r.S ≤ 0 := by
    have h := mul_nonpos_of_nonpos_of_nonneg hL hM.le
    rwa [growthL, div_mul_cancel₀ _ hM.ne'] at h
  unfold growthLambdaOrd growthLambda
  push_cast
  rw [show (r.W.κ : ℝ) = r.k from rfl, div_self hk, log_one, add_zero, exp_le_exp, exp_le_one_iff]
  refine ⟨?_, div_nonpos_of_nonpos_of_nonneg hnum (by linarith)⟩
  have h := div_le_div_of_nonneg_left (neg_nonneg.2 hnum) hM (show r.M ≤ r.M+1 by linarith)
  rw [neg_div, neg_div] at h
  unfold growthL
  linarith

/-- The single ordinary entropy cap used in the mixed-radius specialization. -/
def GrowthEntropyBound (r : Run a d D) (E : ℝ) : Prop :=
  E ≤ exp 1 * r.growthAo * ((D+1)/r.t)

private theorem growth_degree_le_residual (ha : 0 < a) (ha' : a < 1) (hD : 0 < D)
    (hm : 0 < r.m) (hS : 0 < r.S) (hf : r.growthAfLog ≤ 1) {E : ℝ}
    (hE : r.GrowthEntropyBound E) :
    r.growthDegree E ≤ (r.M+1+r.growthResidual)/(r.M+2) := by
  have hM := r.M_pos hm
  have ht := r.t_pos hm
  obtain ⟨hLlo, hLhi, _⟩ := r.growth_log_parameters ha ha' hD hm
  obtain ⟨hlambdale, hlambda1⟩ := r.growth_lambda_bounds hS hLhi hm
  have hlambdao : 0 < r.growthLambdaOrd := exp_pos _
  have hlambdao1 : r.growthLambdaOrd ≤ 1 := hlambdale.trans hlambda1
  have hdef : 1 - r.growthLambdaOrd ≤ D/r.t := by
    have h := add_one_le_exp r.growthL
    dsimp [growthLambdaOrd]
    linarith
  have hgap : 0 ≤ 1 - r.growthLambda r.W.κ := sub_nonneg.2 hlambda1
  have hgap' : 1 - r.growthLambda r.W.κ ≤ D/r.t := by linarith
  have hAf0 : 0 ≤ r.growthAfLog := div_nonneg
    (mul_nonneg (by norm_num) (log_nonneg (by linarith))) (by linarith)
  have hAfb : 0 ≤ r.growthAf-1 := sub_nonneg.2 (one_le_exp hAf0)
  have hAf : r.growthAf-1 ≤ exp 1 * r.growthAfLog := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-r.growthAfLog)) (exp_nonneg r.growthAfLog)
    rw [← exp_add, neg_add_cancel, exp_zero] at h
    have he := mul_le_mul_of_nonneg_right (exp_le_exp.2 hf) hAf0
    unfold growthAf
    nlinarith only [h, he]
  have hco : 0 ≤ exp 1 * r.growthAo * ((D+1)/r.t) := by
    have hao : 0 ≤ r.growthAo := div_nonneg
      (mul_nonneg (by norm_num) (log_nonneg (by linarith))) hM.le
    positivity
  have hEterm : r.M * r.growthLambdaOrd * E ≤ (3 * exp 1 * (D+1)) * r.growthLogRoot := by
    have h₁ := mul_le_mul_of_nonneg_left hE (mul_nonneg hM.le hlambdao.le)
    have h₂ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlambdao1 hM.le) hco
    calc
      _ ≤ r.M * 1 * (exp 1 * r.growthAo * ((D+1)/r.t)) := h₁.trans h₂
      _ = _ := by unfold growthAo growthLogRoot; field_simp
  have hFterm : (r.M+1) * (r.growthAf-1) * (1-r.growthLambda r.W.κ) ≤
      (3 * exp 1 * D) * r.growthLogRoot := by
    calc
      _ ≤ (r.M+1) * (exp 1*r.growthAfLog) * (D/r.t) :=
        (mul_le_mul_of_nonneg_left hgap' (mul_nonneg (show 0 ≤ r.M+1 by linarith) hAfb)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAf (show 0 ≤ r.M+1 by linarith))
            (show 0 ≤ D/r.t by positivity))
      _ = _ := by unfold growthAfLog growthLogRoot; field_simp
  have hbase : r.M*r.growthLambdaOrd + (r.M+1)*(1-r.growthLambda r.W.κ) ≤ r.M + D/r.t := by
    have h := mul_le_mul_of_nonneg_left hlambdale (by linarith : 0 ≤ r.M+1)
    nlinarith only [h, hdef]
  unfold growthDegree growthResidual
  rw [r.growth_lambda_end ha.le hS]
  apply div_le_div_of_nonneg_right _ (by linarith)
  nlinarith only [hbase, hEterm, hFterm]

theorem eventually_growthBounds (ha : 0 < a) (ha' : a < 1/2) (hd : 0 < d) (hD : d < D)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r in large a d D,
      (∀ i, |r.growthBi i| ≤ 1 ∧ |r.growthBi i| ≤ (D+1)/r.t) ∧
      r.growthAo ≤ 1 ∧ r.growthAo ≤ (D+1)/r.t ∧ 0 ≤ r.growthAo ∧
      (∀ E, r.GrowthEntropyBound E → r.growthDegree E < 1 - 1/r.M + η/r.M) ∧
      r.W.cFull r.W.w₀ / (r.M+2) < 2/r.M ∧ r.W.cFull r.W.w₀ < 3/2 := by
  have ha1 : a < 1 := by linarith
  have Dp : 0 < D := hd.trans hD
  have ht : Tendsto (fun r : Run a d D => D/r.t) (large a d D) (𝓝 0) := t_top.const_div_atTop D
  have haf := (continuous_exp.tendsto 0).comp (growthAfLog_tendsto (a:=a) (d:=d) (D:=D))
  have haf' : Tendsto (growthAf : Run a d D → ℝ) (large a d D) (𝓝 1) := by
    change Tendsto (fun r : Run a d D => exp r.growthAfLog) _ _
    simpa [Function.comp_def] using haf
  filter_upwards [m_pos (a:=a) (d:=d) (D:=D),
    (S_top (a:=a) (D:=D) hd).eventually (eventually_gt_atTop 0),
    ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1),
    (growthAfLog_tendsto (a:=a) (d:=d) (D:=D)).eventually_lt_const (by norm_num : (0 : ℝ) < 1),
    haf'.eventually_lt_const (by norm_num : (1 : ℝ) < 3/2),
    (growth_logRoot_tendsto (a:=a) (d:=d) (D:=D)).eventually_lt_const (by norm_num : (0 : ℝ) < 1/3),
    (growthResidual_tendsto (a:=a) (d:=d) (D:=D)).eventually_lt_const (show 0 < η/2 by positivity),
    (M_top (a:=a) (d:=d) (D:=D)).eventually (eventually_gt_atTop (4/η))] with r hm hS hDsmall hf hAf hb hR hMlarge
  have hM := r.M_pos hm
  have hroot := r.t_pos hm
  obtain ⟨_, _, hbi⟩ := r.growth_log_parameters ha ha1 Dp hm
  have hDlarge : D/r.t ≤ (D+1)/r.t :=
    div_le_div_of_nonneg_right (by linarith) hroot.le
  have hao : r.growthAo ≤ 1/r.t := by
    have h := (div_lt_iff₀ hroot).1 hb
    have he : (1/r.t) * r.M = r.t := by
      rw [← r.t_sq]
      field_simp
    apply (div_le_iff₀ hM).2
    rw [he]
    linarith
  have ht1 : 1 ≤ r.t := by
    have hr := (le_sqrt (show (0 : ℝ) ≤ 1 by norm_num) r.M_nonneg).2
    apply hr
    norm_num
    change (1 : ℝ) ≤ (r.m : ℝ)
    exact_mod_cast hm
  have hc : r.W.cFull r.W.w₀ < 3/2 := by
    rw [r.growth_cFull, r.growth_lambda_end ha.le hS, mul_one]
    exact hAf
  refine ⟨fun i => ⟨(hbi i).trans hDsmall.le, (hbi i).trans hDlarge⟩,
    hao.trans ((div_le_iff₀ hroot).2 (by simpa using ht1)),
    hao.trans (div_le_div_of_nonneg_right (by linarith) hroot.le),
    div_nonneg (mul_nonneg (by norm_num) (log_nonneg (by linarith))) hM.le, ?_, ?_, hc⟩
  · intro E hE
    apply (r.growth_degree_le_residual ha ha1 Dp hm hS hf.le hE).trans_lt
    have hlarge : 4 < r.M*η := (div_lt_iff₀ hη).1 hMlarge
    rw [div_lt_iff₀ (by linarith : 0 < r.M+2)]
    have hdiv : 2/r.M < η/2 := (div_lt_iff₀ hM).2 (by nlinarith)
    have heq : (1 - 1/r.M + η/r.M) * (r.M+2) =
        r.M+1 + η + 2*(η/r.M) - 2/r.M := by field_simp; ring
    rw [heq]
    linarith [show 0 ≤ η/r.M by positivity]
  · calc
      _ < 2/(r.M+2) := div_lt_div_of_pos_right (hc.trans (by norm_num)) (by linarith)
      _ ≤ 2/r.M := div_le_div_of_nonneg_left (by norm_num) hM (by linarith)

end

end PiClose.Run

#print axioms PiClose.Run.eventually_growthBounds
