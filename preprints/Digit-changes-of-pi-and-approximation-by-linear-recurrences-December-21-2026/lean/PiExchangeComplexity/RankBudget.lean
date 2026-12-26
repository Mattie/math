import PiExchangeComplexity.Scales
import PiExchangeComplexity.RankScale

/-! Bounds for the zeroth jet cost and the price of each normal dimension. -/
namespace PiExchange
open Real

theorem rankScale_le (a : ℕ) :
    rankScale (dim a) (sig a) ≤ (W a : ℝ) ^ 17 := by
  have hw : (64:ℝ) ≤ W a := by exact_mod_cast W64 a
  have hm : (dim a:ℝ) ≤ (W a:ℝ)^4 := by exact_mod_cast (dim_bounds a).2
  have hw4 : (1:ℝ) ≤ (W a:ℝ)^4 := one_le_pow₀ (by linarith)
  have hm2 : (dim a:ℝ)+2 ≤ (W a:ℝ)^5 := by
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left hw (show (0:ℝ) ≤ (W a:ℝ)^4 by positivity)]
  have hm1 : (dim a:ℝ)+1 ≤ (W a:ℝ)^5 := by linarith
  have hh : (100:ℝ) ≤ (W a:ℝ)^2 := by nlinarith
  unfold rankScale sig
  push_cast
  rw [div_div_eq_mul_div, div_one]
  refine le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hm2 2)
    (mul_le_mul hh hm1 (by positivity) (by positivity)) (by positivity) (by positivity)) ?_
  exact le_of_eq (by ring)

theorem upper_jet_power (a : ℕ) (z : ℝ) (hz : 0 < z) (hu : z ≤ 1 + t a ^ 2) :
    z ^ dim a ≤ (W a : ℝ) ^ 200 := by
  have hw : (64:ℝ) ≤ W a := by exact_mod_cast W64 a
  have he : (dim a:ℝ) * t a ^ 2 = 100 * ((a:ℝ)+6) := by
    unfold dim t
    push_cast
    field_simp
  have hw' : (a:ℝ)+6 ≤ 2 * log (W a) := by
    rw [W, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_add, Nat.cast_ofNat]
    linarith [mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ log 2 by linarith [log_two_gt_d9])
      (show (0:ℝ) ≤ (a:ℝ)+6 by positivity)]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow, Real.log_pow]
  norm_num
  linarith [mul_le_mul_of_nonneg_left (show log z ≤ t a ^ 2 by
    linarith [Real.log_le_sub_one_of_pos hz]) (Nat.cast_nonneg (α := ℝ) (dim a))]

theorem zeroth_budget (a : ℕ) (v : ℝ) (hv : 0 ≤ v) (hs : v ≤ 2 * (W a : ℝ) ^ 200) :
    rankScale (dim a) (sig a) * v ≤ D a := by
  have hw : (64:ℝ) ≤ W a := by exact_mod_cast W64 a
  unfold D
  rw [Nat.cast_pow]
  refine (mul_le_mul (rankScale_le a) hs hv (by positivity)).trans ?_
  calc
    _ ≤ (W a:ℝ)^17 * ((W a:ℝ) * (W a:ℝ)^200) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        (by positivity)
    _ = (W a:ℝ)^218 := by rw [← pow_succ', ← pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)

end PiExchange
