import OrdinaryAllowances

namespace PiClose
open Real

noncomputable def ordinaryMeanLimit (m t E : ℝ) : ℝ :=
  (1 + m * ordinaryLambdaO m t * (1 + E) + (m + 1) * ordinaryAf m *
    (ordinaryLambda m t (ordinaryK m t) - ordinaryLambda m t (ordinaryKappa m t))) / (m + 2)

theorem OrdinaryRegular.t_le_one {m t : ℝ} (h : OrdinaryRegular m t) : t ≤ 1 := by
  have he : (2 : ℝ) ≤ exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  linarith [Real.exp_le_exp.mp (h.exp_near.trans he)]

theorem ordinary_lambdaO_log_mul_U {m t : ℝ} (h : OrdinaryRegular m t) :
    log (ordinaryLambdaO m t * ordinaryU m t) = log (ordinaryK m t) / m := by
  have hu := ordinary_U_pos h.m_pos.le (t := t)
  unfold ordinaryLambdaO
  rw [Real.log_mul (Real.exp_pos _).ne' hu.ne', Real.log_exp]
  ring

theorem ordinary_lambdaO_le_lambdaKappa {m t : ℝ} (h : OrdinaryRegular m t) :
    ordinaryLambdaO m t ≤ ordinaryLambda m t (ordinaryKappa m t) := by
  have hκ : 0 < ordinaryKappa m t := zero_lt_one.trans_le h.kappa_large
  have hlo : 0 < ordinaryLambdaO m t := Real.exp_pos _
  have hlogu := (ordinary_log_U_bounds h.m_pos.le (t := t)).1
  apply (Real.log_le_log_iff hlo (ordinary_lambda_pos h hκ)).mp
  rw [ordinary_lambda_log h hκ, ordinaryLambdaO, Real.log_exp]
  have he : (log (ordinaryK m t) + log (ordinaryKappa m t) - log (ordinaryKappa m t) -
      m * log (ordinaryU m t)) / (m + 1) =
      m / (m + 1) * (log (ordinaryK m t) / m - log (ordinaryU m t)) := by
    have hm := h.m_pos
    field_simp
    ring
  rw [he]
  have ht := h.t_pos
  have hlogK := h.logK_small
  have hh : log (ordinaryK m t) / m - log (ordinaryU m t) ≤ 0 := by linarith
  have hs : m / (m + 1) ≤ 1 := (div_le_one (by linarith [h.m_pos])).mpr (by linarith)
  simpa only [one_mul] using mul_le_mul_of_nonpos_right hs hh

theorem ordinary_Af_minus_one {m t : ℝ} (h : OrdinaryRegular m t) :
    ordinaryAf m - 1 ≤ 6 * log (m + 1) / m := by
  let a := 3 * log (m + 1) / (m + 1)
  have hm := h.m_pos
  have hlog := h.log_m_succ_ge_one
  have ha₀ : 0 ≤ a := by dsimp [a]; positivity
  have ha₁ : a ≤ 3 * log (m + 1) / m :=
    div_le_div_of_nonneg_left (by positivity) hm (by linarith)
  have ha : a ≤ 1/2 := by linarith [ha₁.trans h.allowance_small, h.t_le_one]
  have he := Real.exp_bound_div_one_sub_of_interval ha₀ (ha.trans_lt (by norm_num))
  have hbound : 1 / (1 - a) ≤ 1 + 2*a := by
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith [mul_nonneg ha₀ (show 0 ≤ 1 - 2*a by linarith)]
  change exp a - 1 ≤ _
  have heq : 2 * (3 * log (m + 1) / m) = 6 * log (m + 1) / m := by ring
  linarith [he.trans hbound]

theorem ordinary_mean_limit_bound {m t E : ℝ} (h : OrdinaryRegular m t)
    (hE : 0 ≤ E)
    (hEb : E ≤ exp 1 * (3 * log (m + 1) / m) *
      max (3 * log (m + 1) / m) |log (ordinaryLambdaO m t * ordinaryU m t)|) :
    ordinaryMeanLimit m t E ≤ 1 + 30 * t * log (m + 1) / m := by
  have hm := h.m_pos
  have hκ : 0 < ordinaryKappa m t := zero_lt_one.trans_le h.kappa_large
  have hlo := ordinary_lambdaO_le_lambdaKappa h
  have hmid := ordinary_lambda_mono h hκ h.kappa_lt_K.le
  have hLam := ordinary_lambda_at_K_le_one h
  have hAf : 1 ≤ ordinaryAf m := by
    have hl := h.log_m_succ_ge_one
    exact Real.one_le_exp (by positivity)
  have hdiff : 1 - ordinaryLambdaO m t ≤ 2*t := by
    have h₀ : log (ordinaryU m t) - log (ordinaryK m t) / m ≤ 2*t := by
      have hK := h.logK_nonneg
      have hp : 0 ≤ log (ordinaryK m t) / m := by positivity
      linarith [h.u_near]
    have he := Real.one_sub_le_exp_neg (log (ordinaryU m t) - log (ordinaryK m t) / m)
    rw [neg_sub] at he
    unfold ordinaryLambdaO
    linarith
  have hE' : E ≤ 9 * t * log (m + 1) / m := by
    rw [ordinary_lambdaO_log_mul_U h, abs_of_nonneg (by positivity : 0 ≤ log (ordinaryK m t) / m)] at hEb
    have hz := h.log_m_succ_ge_one
    have hmax : max (3 * log (m + 1) / m) (log (ordinaryK m t) / m) ≤ t :=
      max_le (h.allowance_small.trans (by linarith [h.t_pos])) (h.logK_small.trans (by linarith [h.t_pos]))
    have hA : 0 ≤ 3 * log (m + 1) / m := by positivity
    have he : exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    calc
      _ ≤ _ := hEb
      _ ≤ (3 * (3 * log (m + 1) / m)) * t := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right he hA) hmax (by positivity) (by positivity)
      _ = _ := by ring
  exact ordinary_mean_simplify (by linarith [h.m_large]) h.t_pos.le hE
    (Real.exp_pos _).le hlo hmid hLam hAf hdiff (ordinary_Af_minus_one h) hE'

end PiClose
