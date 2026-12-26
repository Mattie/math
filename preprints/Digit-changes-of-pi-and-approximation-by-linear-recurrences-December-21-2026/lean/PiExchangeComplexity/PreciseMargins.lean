import PiExchangeComplexity.Scales

namespace PiExchange
open Real

/-- The stronger power used for the collision branch in §6.2. -/
theorem collisionGrowth (a : ℕ) (z : ℝ) (h : 1 + t a ^ 2 ≤ z) :
    (W a : ℝ) ^ 50 ≤ z ^ dim a := by
  have ht := (t_bounds a).2.1
  have htp := (t_bounds a).1
  have hw : (64 : ℝ) ≤ W a := by exact_mod_cast W64 a
  have hz : 0 < z := by linarith [sq_nonneg (t a)]
  have hl : t a ^ 2 / 2 ≤ log z := by
    have hx := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
    rw [Real.log_inv] at hx
    have hy : z⁻¹ ≤ 1 - t a ^ 2 / 2 := by
      rw [inv_le_iff_one_le_mul₀ hz]
      have tt : t a ^ 2 ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ 1 - t a ^ 2 / 2 by linarith),
        mul_le_mul_of_nonneg_right tt (sq_nonneg (t a))]
    linarith
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow, Real.log_pow]; norm_num
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (dim a)), scale_mass a]

theorem jetDecay (a : ℕ) :
    let z := (1+t a/2)*(1-t a)
    z ≤ 1-t a/2 ∧ z^dim a ≤ exp (-(dim a:ℝ)*t a/2) ∧
    exp (-(dim a:ℝ)*t a/2) ≤ 1/(W a:ℝ)^100 := by
  dsimp only
  obtain ⟨tp,ts,_⟩ := t_bounds a
  have hw : (64:ℝ) ≤ W a := by exact_mod_cast W64 a
  have zpos := mul_pos (show (0:ℝ) < 1+t a/2 by linarith) (show 0 < 1-t a by linarith)
  have upper : (1+t a/2)*(1-t a) ≤ 1-t a/2 := by nlinarith
  refine ⟨upper,?_,?_⟩
  · apply (Real.log_le_iff_le_exp (pow_pos zpos _)).mp
    rw [Real.log_pow]
    linarith [mul_le_mul_of_nonneg_left
      (show log ((1+t a/2)*(1-t a)) ≤ -(t a/2) by linarith [Real.log_le_sub_one_of_pos zpos])
      (Nat.cast_nonneg (α := ℝ) (dim a))]
  · apply (Real.le_log_iff_exp_le (by positivity)).mp
    rw [Real.log_div (by norm_num) (by positivity),Real.log_one,Real.log_pow]
    norm_num
    linarith [scale_mass a, mul_le_mul_of_nonneg_left (show t a^2 ≤ t a/2 by nlinarith)
      (Nat.cast_nonneg (α := ℝ) (dim a))]

theorem reciprocalMargin (a : ℕ) (ws : ℝ) (h : (D a:ℝ) < ws) : 1/ws < t a^10 := by
  have wp : (64:ℝ) ≤ W a := by exact_mod_cast W64 a
  rw [t,div_pow,one_pow]
  exact one_div_lt_one_div_of_lt (by positivity)
    (lt_trans (by exact_mod_cast (D_large a).1) h)

end PiExchange
