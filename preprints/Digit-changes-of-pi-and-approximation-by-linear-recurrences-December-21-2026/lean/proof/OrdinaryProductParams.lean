import OrdinaryEndpoint
import OrdinaryMeanLimit

namespace PiClose
open Real Filter OAI.PiExponent
open scoped Topology BigOperators

noncomputable def ordinaryQHeight (a : ℚ) : ℚ := ⌈log (a.den : ℝ)⌉₊

noncomputable def ordinaryQU (m : ℕ) (x : ℝ) : ℚ :=
  (1 + 1 / (50 * ((m : ℚ) + 1))) * ordinaryRho (m : ℝ) x

noncomputable def ordinaryQKappa (m : ℕ) (x : ℝ) : ℚ :=
  2 * (ordinaryK (m : ℝ) (ordinaryT (m : ℝ) x) : ℚ)^2 / ordinaryQU m x ^ m

theorem ordinary_cast_height (a : ℚ) :
    (ordinaryQHeight a : ℝ) = (⌈log (a.den : ℝ)⌉₊ : ℝ) := by
  simp [ordinaryQHeight]

theorem ordinary_cast_U (m : ℕ) (x : ℝ) :
    (ordinaryQU m x : ℝ) = ordinaryU (m : ℝ) (ordinaryT (m : ℝ) x) := by
  unfold ordinaryQU ordinaryU ordinaryT
  push_cast
  rw [Real.exp_log (ordinary_rho_bounds (m : ℝ) x).1]

theorem ordinary_cast_kappa (m : ℕ) (x : ℝ) :
    (ordinaryQKappa m x : ℝ) = ordinaryKappa (m : ℝ) (ordinaryT (m : ℝ) x) := by
  unfold ordinaryQKappa ordinaryKappa
  push_cast
  rw [ordinary_cast_U, Real.rpow_natCast]

theorem ordinary_positive_center {m : ℕ} {x : ℝ}
    (a : Fin m → ℚ) (ha : ∀ i, OrdinaryApprox (1 / x) (a i)) (i : Fin m) :
    approximatePeriod (a i).num (a i).den ≠ 0 := by
  have hn := ordinary_numerator_nonzero (ha i)
  unfold approximatePeriod
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    (by exact_mod_cast hn)) (by exact_mod_cast (a i).den_pos.ne')

theorem ordinary_clears_first {m t : ℝ} (h : OrdinaryRegular m t) {w : ℝ}
    (hw : 0 < w) (hwK : w ≤ ordinaryK m t) :
    ordinaryAllowance m t w * ordinaryKappa m t ≤ m^2 := by
  have hm := h.m_pos
  have hlog : log m ≤ m := (Real.log_le_sub_one_of_pos hm).trans (by linarith)
  have hsq : sqrt (m * log m) ≤ m := by
    calc
      _ ≤ sqrt (m^2) := Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left hlog hm.le])
      _ = m := Real.sqrt_sq hm.le
  have hκ : ordinaryKappa m t ≤ 2*m :=
    (ordinary_kappa_bounds h.m_exp h.t_pos.le).2.trans (by linarith)
  have hκ₀ : 0 ≤ ordinaryKappa m t := zero_le_one.trans h.kappa_large
  have hc₀ := (ordinary_allowance_pos h hw).le
  have hc := (ordinary_allowance_max h hw hwK).le
  have hh := mul_le_mul hc hκ hκ₀ (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith [h.m_large, mul_le_mul_of_nonneg_right h.m_large hm.le]

theorem ordinary_product_gap_real {m : ℕ} {x : ℝ} (hx : 1 < x)
    (h : OrdinaryRegular (m : ℝ) (ordinaryT m x))
    (a : Fin m → ℚ) (ha : ∀ i, OrdinaryApprox (1 / x) (a i))
    (hheight : ∀ i, (m : ℝ)^2 ≤ log (a i).den) (hinc : StrictMono (fun i => (a i).den))
    {w : ℝ} (hw : ordinaryKappa (m : ℝ) (ordinaryT m x) ≤ w)
    (hwK : w ≤ ordinaryK (m : ℝ) (ordinaryT m x)) :
    ∀ i j : Fin m, i < j →
      ordinaryAllowance (m : ℝ) (ordinaryT m x) w * ordinaryU (m : ℝ) (ordinaryT m x) *
        (ordinaryQHeight (a i) : ℝ) ≤ (ordinaryQHeight (a j) : ℝ) := by
  intro i j hij
  let t := ordinaryT (m : ℝ) x
  let c := ordinaryAllowance m t w
  let u := ordinaryU m t
  have hwp : 0 < w := (zero_lt_one.trans_le h.kappa_large).trans_le hw
  have hc : 0 < c := ordinary_allowance_pos h hwp
  have hu : 0 < u := ordinary_U_pos h.m_pos.le
  have hg : t ≤ log (1 + 1 / x) - 4 * log ((m : ℝ) + 1) / m :=
    (ordinary_rho_bounds (m : ℝ) x).2.2
  have hlog := h.log_m_succ_ge_one
  have hm := h.m_pos
  have hpad : 4 / (m : ℝ)^2 ≤ log ((m : ℝ) + 1) / (2 * m) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h1 : 8 * (m : ℝ) ≤ (m : ℝ)^2 := by
      nlinarith [mul_le_mul_of_nonneg_right h.m_large hm.le]
    nlinarith [mul_le_mul_of_nonneg_right hlog (sq_nonneg (m : ℝ))]
  have hlog_ratio := ordinary_allowance_log_ratio h hwp hwK
  have hrat : c*u ≤ (1 + 1 / x) * exp (-4 / (m : ℝ)^2) := by
    have hsum : (7 : ℝ) * log ((m : ℝ) + 1) / (2 * m) +
        log ((m : ℝ) + 1) / (2 * m) = 4 * log ((m : ℝ) + 1) / m := by ring
    have hh : log (c*u) ≤ log (1 + 1 / x) - 4 / (m : ℝ)^2 := by
      change log (c*u) ≤ t + 7 * log ((m : ℝ) + 1) / (2 * m) at hlog_ratio
      linarith only [hsum, hg, hpad, hlog_ratio]
    have he := Real.exp_le_exp.mpr hh
    rw [Real.exp_log (mul_pos hc hu), sub_eq_add_neg, Real.exp_add, Real.exp_log (by positivity)] at he
    simpa only [neg_div] using he
  have hne : a i ≠ a j := fun he => (hinc hij).ne (congrArg Rat.den he)
  have hh₄ : 4 ≤ (m : ℝ)^2 := by
    nlinarith [h.m_large, mul_le_mul_of_nonneg_right h.m_large hm.le]
  have hh := ordinary_rounded_gap (show 0 ≤ 1 / x by positivity) hh₄ (ha i) (ha j)
    hne (hinc hij).le (hheight i)
  rw [ordinary_cast_height, ordinary_cast_height]
  apply (le_div_iff₀ ?_).mp (hrat.trans hh)
  exact (hm.trans_le (by nlinarith [h.m_large, mul_le_mul_of_nonneg_right h.m_large hm.le] :
    (m : ℝ) ≤ (m : ℝ)^2)).trans_le ((hheight i).trans (Nat.le_ceil _))

theorem ordinary_product_volume_real {m : ℕ} {t w : ℝ} (h : OrdinaryRegular (m : ℝ) t)
    (hw : ordinaryKappa (m : ℝ) t ≤ w) :
    (((m : ℝ) + 1) * ordinaryK m t < ordinaryAllowanceO m t ^ m * ordinaryU m t ^ m) ∧
    (((m : ℝ) + 1) * ordinaryK m t < ordinaryAllowance m t w ^ m * ordinaryU m t ^ m) ∧
    (((m : ℝ) + 1)^2 * ordinaryK m t * (w / ordinaryKappa m t) <
      ordinaryAllowance m t w ^ (m + 1) * ordinaryU m t ^ m) := by
  have hm := h.m_pos
  have hk : (0 : ℝ) < ordinaryK m t := by exact_mod_cast h.K_pos
  have hu := ordinary_U_pos hm.le (t := t)
  have hκ : 0 < ordinaryKappa (m : ℝ) t := zero_lt_one.trans_le h.kappa_large
  have hwp : 0 < w := hκ.trans_le hw
  have hOrd := ordinary_allowanceO_volume h
  simp only [Real.rpow_natCast] at hOrd
  have hFull := ordinary_allowance_volume h hwp
  rw [← Nat.cast_succ, Real.rpow_natCast, Real.rpow_natCast] at hFull
  push_cast at hFull
  have hsucc : 1 < (m : ℝ) + 1 := by linarith
  have hOrd' : ((m : ℝ) + 1) * ordinaryK m t < ordinaryAllowanceO m t ^ m * ordinaryU m t ^ m := by
    rw [hOrd]
    have hh : (m : ℝ) + 1 < ((m : ℝ) + 1)^3 := by
      simpa only [pow_one] using pow_lt_pow_right₀ hsucc (show 1 < 3 by norm_num)
    nlinarith [mul_lt_mul_of_pos_right hh hk]
  have hc : 0 ≤ ordinaryAllowanceO (m : ℝ) t := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  refine ⟨hOrd', hOrd'.trans_le (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hc (ordinary_allowanceO_le_full h hw) m) (by positivity)), ?_⟩
  rw [hFull]
  have hh : ((m : ℝ) + 1)^2 < ((m : ℝ) + 1)^3 :=
    pow_lt_pow_right₀ hsucc (show 2 < 3 by norm_num)
  have hh' := mul_lt_mul_of_pos_right hh (show 0 < (ordinaryK m t : ℝ) * (w / ordinaryKappa m t) by positivity)
  convert hh' using 1 <;> ring

end PiClose
