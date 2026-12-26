import OrdinaryRegular

namespace PiClose
open Real

theorem OrdinaryRegular.m_pos {m t : ℝ} (h : OrdinaryRegular m t) : 0 < m := by
  linarith [h.m_large]

theorem OrdinaryRegular.K_pos {m t : ℝ} (h : OrdinaryRegular m t) : 0 < ordinaryK m t :=
  ordinary_K_pos ((Real.exp_le_exp.mpr (by norm_num)).trans h.m_exp) h.t_pos.le

theorem OrdinaryRegular.logK_nonneg {m t : ℝ} (h : OrdinaryRegular m t) :
    0 ≤ log (ordinaryK m t) :=
  Real.log_nonneg (by exact_mod_cast h.K_pos)

theorem OrdinaryRegular.log_m_succ_ge_one {m t : ℝ} (h : OrdinaryRegular m t) :
    1 ≤ log (m + 1) := by
  have hh : exp 1 ≤ m + 1 :=
    ((Real.exp_le_exp.mpr (by norm_num)).trans h.m_exp).trans (by linarith)
  simpa using Real.log_le_log (Real.exp_pos _) hh

theorem ordinary_allowanceO_log (m t : ℝ) :
    log (ordinaryAllowanceO m t) =
      3 * log (m + 1) / m + log (ordinaryK m t) / m - log (ordinaryU m t) := by
  simp only [ordinaryAllowanceO, ordinaryLambdaO, Real.log_mul (Real.exp_pos _).ne'
    (Real.exp_pos _).ne', Real.log_exp]
  ring

theorem ordinary_lambda_pos {m t w : ℝ} (h : OrdinaryRegular m t) (hw : 0 < w) :
    0 < ordinaryLambda m t w := by
  have hu := ordinary_U_pos h.m_pos.le (t := t)
  have hk : (0 : ℝ) < ordinaryK m t := by exact_mod_cast h.K_pos
  have hκ : 0 < ordinaryKappa m t := zero_lt_one.trans_le h.kappa_large
  unfold ordinaryLambda
  positivity

theorem ordinary_lambda_log {m t w : ℝ} (h : OrdinaryRegular m t) (hw : 0 < w) :
    log (ordinaryLambda m t w) =
      (log (ordinaryK m t) + log w - log (ordinaryKappa m t) - m * log (ordinaryU m t)) /
      (m + 1) := by
  have hu := ordinary_U_pos h.m_pos.le (t := t)
  have hk : (0 : ℝ) < ordinaryK m t := by exact_mod_cast h.K_pos
  have hκ : 0 < ordinaryKappa m t := zero_lt_one.trans_le h.kappa_large
  unfold ordinaryLambda
  rw [Real.log_rpow (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_mul hk.ne' hw.ne', Real.log_mul hκ.ne' (by positivity), Real.log_rpow hu]
  ring

theorem ordinary_allowance_pos {m t w : ℝ} (h : OrdinaryRegular m t) (hw : 0 < w) :
    0 < ordinaryAllowance m t w := mul_pos (Real.exp_pos _) (ordinary_lambda_pos h hw)

theorem ordinary_allowance_log {m t w : ℝ} (h : OrdinaryRegular m t) (hw : 0 < w) :
    log (ordinaryAllowance m t w) =
      (3 * log (m + 1) + log (ordinaryK m t) + log w -
        log (ordinaryKappa m t) - m * log (ordinaryU m t)) / (m + 1) := by
  rw [ordinaryAllowance, ordinaryAf, Real.log_mul (Real.exp_pos _).ne' (ordinary_lambda_pos h hw).ne', Real.log_exp, ordinary_lambda_log h hw]
  ring

theorem ordinary_lambda_mono {m t w w' : ℝ} (h : OrdinaryRegular m t)
    (hw : 0 < w) (hle : w ≤ w') : ordinaryLambda m t w ≤ ordinaryLambda m t w' := by
  have hwp := hw.trans_le hle
  apply (Real.log_le_log_iff (ordinary_lambda_pos h hw) (ordinary_lambda_pos h hwp)).mp
  rw [ordinary_lambda_log h hw, ordinary_lambda_log h hwp]
  apply div_le_div_of_nonneg_right _ (by linarith [h.m_pos])
  linarith [Real.log_le_log hw hle]

theorem ordinary_allowance_mono {m t w w' : ℝ} (h : OrdinaryRegular m t)
    (hw : 0 < w) (hle : w ≤ w') : ordinaryAllowance m t w ≤ ordinaryAllowance m t w' :=
  mul_le_mul_of_nonneg_left (ordinary_lambda_mono h hw hle) (Real.exp_pos _).le

theorem ordinary_lambda_at_K {m t : ℝ} (h : OrdinaryRegular m t) :
    ordinaryLambda m t (ordinaryK m t) = (1 / 2 : ℝ) ^ (1 / (m + 1)) := by
  have hk : (0 : ℝ) < ordinaryK m t := by exact_mod_cast h.K_pos
  have hu := ordinary_U_pos h.m_pos.le (t := t)
  unfold ordinaryLambda ordinaryKappa
  congr 1
  field_simp

theorem ordinary_lambda_at_K_le_one {m t : ℝ} (h : OrdinaryRegular m t) :
    ordinaryLambda m t (ordinaryK m t) ≤ 1 := by
  rw [ordinary_lambda_at_K h]
  exact Real.rpow_le_one (by norm_num) (by norm_num) (by have := h.m_pos; positivity)

theorem ordinary_allowanceO_lt_one {m t : ℝ} (h : OrdinaryRegular m t) :
    ordinaryAllowanceO m t < 1 := by
  have hp : 0 < ordinaryAllowanceO m t := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  apply (Real.log_lt_log_iff hp zero_lt_one).mp
  rw [ordinary_allowanceO_log, Real.log_one]
  linarith [h.logK_small, h.allowance_small, h.t_pos, (ordinary_log_U_bounds h.m_pos.le (t := t)).1]

theorem ordinary_allowanceO_le_full {m t w : ℝ} (h : OrdinaryRegular m t)
    (hw : ordinaryKappa m t ≤ w) :
    ordinaryAllowanceO m t ≤ ordinaryAllowance m t w := by
  have hκ : 0 < ordinaryKappa m t := zero_lt_one.trans_le h.kappa_large
  have hco : 0 < ordinaryAllowanceO m t := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  refine le_trans ?_ (ordinary_allowance_mono h hκ hw)
  apply (Real.log_le_log_iff hco (ordinary_allowance_pos h hκ)).mp
  have heq : log (ordinaryAllowance m t (ordinaryKappa m t)) =
      m / (m + 1) * log (ordinaryAllowanceO m t) := by
    rw [ordinary_allowance_log h hκ, ordinary_allowanceO_log]
    field_simp [h.m_pos.ne']
    ring
  rw [heq]
  have hle : m / (m + 1) ≤ 1 := (div_le_one (by linarith [h.m_pos])).mpr (by linarith)
  have hlog : log (ordinaryAllowanceO m t) ≤ 0 :=
    Real.log_nonpos hco.le (ordinary_allowanceO_lt_one h).le
  simpa using mul_le_mul_of_nonpos_right hle hlog

theorem ordinary_allowanceO_ratio {m t : ℝ} (h : OrdinaryRegular m t) :
    1 < ordinaryAllowanceO m t * ordinaryU m t := by
  have hc : 0 < ordinaryAllowanceO m t := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hu := ordinary_U_pos h.m_pos.le (t := t)
  apply (Real.log_lt_log_iff zero_lt_one (mul_pos hc hu)).mp
  rw [Real.log_one, Real.log_mul hc.ne' hu.ne', ordinary_allowanceO_log]
  have hlog := h.log_m_succ_ge_one
  have hK := h.logK_nonneg
  have hm := h.m_pos
  have h₁ : 0 < 3 * log (m + 1) / m := by positivity
  have h₂ : 0 ≤ log (ordinaryK m t) / m := by positivity
  linarith

theorem ordinary_allowance_max {m t w : ℝ} (h : OrdinaryRegular m t) (hw : 0 < w)
    (hwK : w ≤ ordinaryK m t) : ordinaryAllowance m t w < 2 := by
  have hm := h.m_pos
  have hlog := h.log_m_succ_ge_one
  have ha : 3 * log (m + 1) / (m + 1) ≤ t / 8 :=
    (div_le_div_of_nonneg_left (by positivity) hm (by linarith)).trans h.allowance_small
  have ha' : 3 * log (m + 1) / (m + 1) < 2 * t := ha.trans_lt (by linarith [h.t_pos])
  have hAf := (Real.exp_lt_exp.mpr ha').trans_le h.exp_near
  have hLam := (ordinary_lambda_mono h hw hwK).trans (ordinary_lambda_at_K_le_one h)
  exact (mul_le_mul_of_nonneg_left hLam (Real.exp_pos _).le).trans_lt (by simpa [ordinaryAf] using hAf)

theorem ordinary_allowance_log_ratio {m t w : ℝ} (h : OrdinaryRegular m t)
    (hw : 0 < w) (hwK : w ≤ ordinaryK m t) :
    log (ordinaryAllowance m t w * ordinaryU m t) ≤
      t + 7 * log (m + 1) / (2 * m) := by
  have hm := h.m_pos
  have hu := ordinary_U_pos hm.le (t := t)
  have hc := ordinary_allowance_pos h hw
  have hLam := (ordinary_lambda_mono h hw hwK).trans (ordinary_lambda_at_K_le_one h)
  have hlogLam := Real.log_nonpos (ordinary_lambda_pos h hw).le hLam
  rw [Real.log_mul hc.ne' hu.ne', ordinaryAllowance, ordinaryAf,
    Real.log_mul (Real.exp_pos _).ne' (ordinary_lambda_pos h hw).ne', Real.log_exp]
  have hw₁ := (ordinary_log_U_bounds hm.le (t := t)).2
  have hl := h.log_m_succ_ge_one
  have h₁ : 3 * log (m + 1) / (m + 1) ≤ 3 * log (m + 1) / m :=
    div_le_div_of_nonneg_left (by positivity) hm (by linarith)
  have h₂ : 1 / (50 * (m + 1)) ≤ log (m + 1) / (2 * m) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ 50 * (m + 1) by positivity)]
  have he : 3 * log (m + 1) / m + log (m + 1) / (2 * m) =
      7 * log (m + 1) / (2 * m) := by ring
  linarith

theorem ordinary_allowanceO_volume {m t : ℝ} (h : OrdinaryRegular m t) :
    ordinaryAllowanceO m t ^ m * ordinaryU m t ^ m = ordinaryK m t * (m + 1)^3 := by
  have hc : 0 < ordinaryAllowanceO m t := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hu := ordinary_U_pos h.m_pos.le (t := t)
  have hK : (0 : ℝ) < ordinaryK m t := by exact_mod_cast h.K_pos
  have hm := h.m_pos
  apply (Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hc, Real.log_rpow hu,
    Real.log_mul hK.ne' (by positivity), Real.log_pow, ordinary_allowanceO_log]
  push_cast
  field_simp
  ring

theorem ordinary_allowance_volume {m t w : ℝ} (h : OrdinaryRegular m t) (hw : 0 < w) :
    ordinaryAllowance m t w ^ (m+1) * ordinaryU m t ^ m =
      (ordinaryK m t * w / ordinaryKappa m t) * (m + 1)^3 := by
  have hc := ordinary_allowance_pos h hw
  have hu := ordinary_U_pos h.m_pos.le (t := t)
  have hK : (0 : ℝ) < ordinaryK m t := by exact_mod_cast h.K_pos
  have hκ : 0 < ordinaryKappa m t := zero_lt_one.trans_le h.kappa_large
  have hm := h.m_pos
  apply (Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hc, Real.log_rpow hu,
    Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_div (by positivity) hκ.ne', Real.log_mul hK.ne' hw.ne', ordinary_allowance_log h hw]
  push_cast
  field_simp
  ring

end PiClose
