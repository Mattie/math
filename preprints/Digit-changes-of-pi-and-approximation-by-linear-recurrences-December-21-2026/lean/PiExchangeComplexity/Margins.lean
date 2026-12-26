import PiExchangeComplexity.Scales

namespace PiExchange

/-- Rational choices and the two gaps, before and after shrinking. -/
theorem margins (a : ℕ) (δ : ℝ) (hd : 0 ≤ δ) (hd' : δ ≤ 1) :
    ∃ θ A B C : ℚ,
      (θ : ℝ) = 1 - t a ∧ (A : ℝ) = 1 - t a/2 - 2*t a^2 ∧
      (B : ℝ) = 1 - t a/2 - t a^2 ∧ (C : ℝ) = 1 + t a/2 ∧
      1/2 < (θ : ℝ) ∧ (θ : ℝ) < A ∧ (A : ℝ) < B ∧ (B : ℝ) < 1 ∧
      1 < (C : ℝ) ∧ (C : ℝ)*B ≤ 1 - t a^2 ∧ (C : ℝ)*θ ≤ 1 - t a^2 ∧
      1 + t a^2/2 ≤ (C : ℝ)*θ/B ∧ 1 + t a^2 ≤ (B : ℝ)/A ∧
      25*t a^2 ≤ (1+δ+u a)*((A : ℝ)-θ) - (1 - (1-δ)*B - δ*θ) ∧
      20*t a^2 ≤ (1+δ+u a)*((A : ℝ)*(1-t a^2)-θ) -
        (1 - ((1-δ)*B + δ*θ - 2*t a^2)) := by
  let y := 1 / (W a : ℚ)
  have cast : (y : ℝ) = t a := by simp [y,t]
  refine ⟨1-y, 1-y/2-2*y^2, 1-y/2-y^2, 1+y/2, ?_⟩
  push_cast
  rw [cast]
  obtain ⟨hp,hl,hu⟩ := t_bounds a
  rw [hu]
  generalize t a = x at *
  have sq : 0 < x^2 := by positivity
  have xx : 2*x^2 < x/2 := by nlinarith
  have ha : 0 < 1-x/2-2*x^2 := by linarith
  have hb : 0 < 1-x/2-x^2 := by linarith
  have gap : 25*x^2 ≤ (1+δ+64*x)*((1-x/2-2*x^2)-(1-x)) -
      (1-(1-δ)*(1-x/2-x^2)-δ*(1-x)) := by
    linarith [mul_le_mul_of_nonneg_right
      (show 2*(1+δ+64*x)+(1-δ) ≤ 6 by linarith) sq.le]
  refine ⟨rfl,rfl,rfl,rfl, by linarith, by linarith, by linarith, by linarith,
    by linarith, ?_, ?_, ?_, ?_, gap, ?_⟩
  · linarith [show 0 < x^3 by positivity]
  · linarith
  · apply (le_div_iff₀ hb).2
    linarith [show 0 < x^3 by positivity, show 0 < x^4 by positivity]
  · apply (le_div_iff₀ ha).2
    linarith [show 0 < x^3 by positivity, show 0 < x^4 by positivity]
  · have top : (1+δ+64*x)*(1-x/2-2*x^2) ≤ 3 :=
      (mul_le_of_le_one_right (by positivity) (by linarith)).trans (by linarith)
    linarith [mul_le_mul_of_nonneg_right top sq.le]

open Real

private theorem crush {w : ℝ} (hw : 64 ≤ w) (n : ℕ) :
    1024 * w^n < w^(n+2) := by
  rw [pow_add,mul_comm]
  exact mul_lt_mul_of_pos_left (by nlinarith) (by positivity)

/-- A common reserve for the dimension term, label count, collision rate and weights. -/
theorem reserves (a : ℕ) :
    let m := (dim a : ℝ)
    let w := (W a : ℝ)
    (6 * (16 / t a ^ 2) * m + 2) / w^25 + 100 * (1 / w^100) < t a^2/3 ∧
    2 * (m+1) * (1/w^100) < t a^2 ∧
    2 < (log 2 / 4) * ((t a^2)^2 * w^25 / (2*(m+1))) ∧
    (210+8*m) * (1/w^10) < t a^2/3 := by
  have hm : (dim a : ℝ) ≤ (W a : ℝ)^4 := by exact_mod_cast (dim_bounds a).2
  have hw : (64:ℝ) ≤ W a := by exact_mod_cast W64 a
  have m0 : 0 ≤ (dim a : ℝ) := by positivity
  unfold t
  generalize (W a : ℝ) = w at *
  generalize (dim a : ℝ) = m at *
  dsimp only
  have wp : 0 < w := by linarith
  have w1 : 1 ≤ w := by linarith
  have w4 := one_le_pow₀ w1 (n:=4)
  have w6 := one_le_pow₀ w1 (n:=6)
  have w8 := (crush hw 4).trans_le (pow_le_pow_right₀ w1 (by decide : 4+2 ≤ 8))
  have w23 := (crush hw 6).trans_le (pow_le_pow_right₀ w1 (by decide : 6+2 ≤ 23))
  have w98 := w8.trans_le (pow_le_pow_right₀ w1 (by decide : 8 ≤ 98))
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : (6 * (16 / (1/w)^2) * m + 2) / w^25 < (1/w)^2/6 := by
      field_simp
      linarith [mul_le_mul_of_nonneg_left hm (sq_nonneg w)]
    have h2 : 100 * (1/w^100) < (1/w)^2/6 := by
      field_simp
      linarith
    linarith
  · field_simp
    linarith
  · have log2 : 1/2 < log 2 := by linarith [Real.log_two_gt_d9]
    have w21 := w8.trans_le (pow_le_pow_right₀ w1 (by decide : 8 ≤ 21))
    field_simp
    linarith [mul_lt_mul_of_pos_right log2 (show 0 < w^21 by positivity)]
  · field_simp
    linarith

theorem sigma_margins (a : ℕ) : 0 < (sig a : ℝ) ∧
    (1+3*(sig a : ℝ))^(dim a+1) < 2 ∧ (1+(sig a : ℝ))*(1-t a) < 1 := by
  have hm : (W a : ℝ)^2 ≤ dim a := by exact_mod_cast (dim_bounds a).1
  have hw : (64:ℝ) ≤ W a := by exact_mod_cast W64 a
  have eq : (sig a : ℝ) = 1/(100*((dim a : ℝ)+1)) := by simp [sig]
  have hp : 0 < (sig a : ℝ) := by rw [eq]; positivity
  refine ⟨hp, ?_, ?_⟩
  · apply (Real.log_lt_log_iff (by positivity) (by norm_num)).mp
    rw [Real.log_pow, Nat.cast_add,Nat.cast_one]
    have h := Real.log_le_sub_one_of_pos (show 0 < 1+3*(sig a : ℝ) by positivity)
    have he : ((dim a : ℝ)+1)*(3*(sig a : ℝ)) = 3/100 := by rw [eq]; field_simp
    linarith [Real.log_two_gt_d9, mul_le_mul_of_nonneg_left h
      (show 0 ≤ (dim a : ℝ)+1 by positivity)]
  · have h : (sig a : ℝ) < t a := by
      rw [eq, t]
      exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
    nlinarith [(t_bounds a).1]

end PiExchange
