import OrdinarySharp

namespace PiClose
open Real Filter
open scoped Topology

noncomputable def ordinaryU (m t : ℝ) : ℝ := (1 + 1 / (50 * (m + 1))) * exp t

noncomputable def ordinaryKappa (m t : ℝ) : ℝ :=
  2 * (ordinaryK m t : ℝ)^2 / (ordinaryU m t)^m

theorem ordinary_U_pos {m t : ℝ} (hm : 0 ≤ m) : 0 < ordinaryU m t := by
  unfold ordinaryU
  positivity

theorem ordinary_log_U_bounds {m t : ℝ} (hm : 0 ≤ m) :
    t ≤ log (ordinaryU m t) ∧ log (ordinaryU m t) ≤ t + 1 / (50 * (m + 1)) := by
  let a := 1 / (50 * (m + 1))
  have ha : 0 ≤ a := by positivity
  change t ≤ log ((1 + a) * exp t) ∧ log ((1 + a) * exp t) ≤ t + a
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have hlo := Real.log_nonneg (show 1 ≤ 1 + a by linarith)
  have hup := Real.log_le_sub_one_of_pos (show 0 < 1 + a by positivity)
  constructor <;> linarith

theorem ordinary_K_floor_bounds {m t : ℝ} (hm : exp 3 ≤ m) (ht : 0 ≤ t) :
    exp (m * t / 2 + log (m * log m) / 4) / 2 ≤ (ordinaryK m t : ℝ) ∧
    (ordinaryK m t : ℝ) ≤ exp (m * t / 2 + log (m * log m) / 4) := by
  let F := exp (m * t / 2 + log (m * log m) / 4)
  have hm₀ : 0 < m := (Real.exp_pos _).trans_le hm
  have hL : 4 * log 2 ≤ log (m * log m) := by
    have hm'' : 3 ≤ log m := by
      rw [← Real.log_exp 3]
      exact Real.log_le_log (by positivity) hm
    rw [Real.log_mul hm₀.ne' (show log m ≠ 0 by linarith)]
    have hloglog : 0 ≤ log (log m) := Real.log_nonneg (by linarith)
    linarith [Real.log_two_lt_d9]
  have hF : 2 ≤ F := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    have h : 0 ≤ m * t := mul_nonneg hm₀.le ht
    linarith
  have hfloor := Nat.lt_floor_add_one F
  change F / 2 ≤ (⌊F⌋₊ : ℝ) ∧ (⌊F⌋₊ : ℝ) ≤ F
  exact ⟨by linarith, Nat.floor_le (by positivity)⟩

theorem ordinary_log_K_bounds {m t : ℝ} (hm : exp 3 ≤ m) (ht : 0 ≤ t) :
    m * t / 2 + log (m * log m) / 4 - log 2 ≤ log (ordinaryK m t) ∧
    log (ordinaryK m t) ≤ m * t / 2 + log (m * log m) / 4 := by
  have h := ordinary_K_floor_bounds hm ht
  have hlo := Real.log_le_log (by positivity) h.1
  have hup := Real.log_le_log ((by positivity : 0 < exp (m*t/2 + log (m*log m)/4) / 2).trans_le h.1) h.2
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hlo
  rw [Real.log_exp] at hup
  exact ⟨hlo, hup⟩

theorem ordinary_kappa_bounds {m t : ℝ} (hm : exp 3 ≤ m) (ht : 0 ≤ t) :
    exp (-(1 / 50 : ℝ)) / 2 * sqrt (m * log m) ≤ ordinaryKappa m t ∧
    ordinaryKappa m t ≤ 2 * sqrt (m * log m) := by
  have hm₀ : 0 < m := (Real.exp_pos _).trans_le hm
  have hmlog : 0 < log m := by
    have h : exp 0 < exp 3 := Real.exp_lt_exp.mpr (by norm_num)
    rw [Real.exp_zero] at h
    exact Real.log_pos (h.trans_le hm)
  let F := exp (m * t / 2 + log (m * log m) / 4)
  let R := sqrt (m * log m)
  let P := exp (m * t)
  have hF : 0 < F := by positivity
  have hR : 0 < R := by positivity
  have hP : 0 < P := by positivity
  have hF₂ : F^2 = P * R := by
    dsimp [F, P, R]
    rw [← Real.exp_nat_mul]
    push_cast
    rw [show (2 : ℝ) * (m * t / 2 + log (m * log m) / 4) =
      m * t + log (m * log m) * (1 / 2) by ring, Real.exp_add,
      Real.sqrt_eq_rpow, Real.rpow_def_of_pos (mul_pos hm₀ hmlog)]
  have hU := ordinary_log_U_bounds hm₀.le (t := t)
  have hUpos := ordinary_U_pos hm₀.le (t := t)
  have hum : P ≤ ordinaryU m t ^ m ∧
      ordinaryU m t ^ m ≤ P * exp (1 / 50 : ℝ) := by
    rw [Real.rpow_def_of_pos hUpos, ← Real.exp_add]
    constructor
    · exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hU.1 hm₀.le])
    · apply Real.exp_le_exp.mpr
      have hs : (1 / (50 * (m + 1))) * m ≤ 1 / 50 := by
        rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hU.2 hm₀.le]
  have hfloor := ordinary_K_floor_bounds hm ht
  change F / 2 ≤ (ordinaryK m t : ℝ) ∧ (ordinaryK m t : ℝ) ≤ F at hfloor
  have hklo := pow_le_pow_left₀ (show 0 ≤ F / 2 by positivity) hfloor.1 2
  have hkup := pow_le_pow_left₀ (show (0 : ℝ) ≤ ordinaryK m t by positivity) hfloor.2 2
  have hcancel : (exp (-(1/50 : ℝ)) / 2 * R) * (P * exp (1/50 : ℝ)) = P * R / 2 := by
    rw [Real.exp_neg]
    field_simp
  change exp (-(1/50 : ℝ)) / 2 * R ≤ 2 * (ordinaryK m t : ℝ)^2 / (ordinaryU m t)^m ∧
    2 * (ordinaryK m t : ℝ)^2 / (ordinaryU m t)^m ≤ 2 * R
  constructor
  · rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hum.2 (by positivity)).trans (by
      rw [hcancel, ← hF₂]
      nlinarith)
  · rw [div_le_iff₀ (by positivity)]
    exact (show 2 * (ordinaryK m t : ℝ)^2 ≤ 2 * R * P by nlinarith).trans
      (mul_le_mul_of_nonneg_left hum.1 (by positivity))

end PiClose
