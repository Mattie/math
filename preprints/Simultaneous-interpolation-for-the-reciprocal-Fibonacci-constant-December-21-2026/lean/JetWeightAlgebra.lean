module

public import JetRates

@[expose] public section

open scoped PowerSeries BigOperators

namespace Thin

theorem jetQuadraticWeight_mul {φ : ℝ} (hφ : 1 ≤ φ) {D : ℕ} (hD : 0 < D)
    (i j : ℕ) :
    jetQuadraticWeight φ D i*jetQuadraticWeight φ D j ≤ jetQuadraticWeight φ D (i+j) := by
  have hφ0 : 0 < φ := zero_lt_one.trans_le hφ
  have hDr : 0 < (D : ℝ) := by exact_mod_cast hD
  simp only [jetQuadraticWeight, Nat.cast_add, ← Real.rpow_add hφ0]
  apply Real.rpow_le_rpow_of_exponent_le hφ
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hDr.le
  nlinarith only [mul_nonneg (Nat.cast_nonneg i : 0 ≤ (i : ℝ)) (Nat.cast_nonneg j : 0 ≤ (j : ℝ))]

theorem jetWeighted_mul (p q : ℝ⟦X⟧) (R : ℝ) (W : ℕ → ℝ)
    (hR : 0 ≤ R) (hW : ∀ n, 0 ≤ W n) (hWmul : ∀ i j, W i*W j ≤ W (i+j))
    (hp : ∀ n, |PowerSeries.coeff n p| ≤ R^n*W n)
    (hq : ∀ n, |PowerSeries.coeff n q| ≤ R^n*W n) (n : ℕ) :
    |PowerSeries.coeff n (p*q)| ≤ (2*R)^n*W n := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hfit (k : ℕ) : (k : ℝ)+1 ≤ (2:ℝ)^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      have := one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ)) (n := k)
      linarith
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), R^n*W n := by
      apply Finset.sum_le_sum
      intro i hi
      have hin := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      simp only [abs_mul]
      have hwi := hWmul i (n-i)
      rw [Nat.add_sub_of_le hin] at hwi
      calc
        _ ≤ (R^i*W i)*(R^(n-i)*W (n-i)) :=
          mul_le_mul (hp i) (hq (n-i)) (abs_nonneg _) (mul_nonneg (pow_nonneg hR _) (hW _))
        _ = R^n*(W i*W (n-i)) := by
          have hpow : R^i*R^(n-i) = R^n := by rw [← pow_add, Nat.add_sub_of_le hin]
          rw [← hpow]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hwi (pow_nonneg hR _)
    _ = ((n:ℝ)+1)*(R^n*W n) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ ≤ _ := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hfit n) (mul_nonneg (pow_nonneg hR _) (hW _))

/-- The change of coefficient coordinates at the positive roots uses
the same quadratic coefficient weight after the fractional-linear
change of slope. -/
theorem jet_forward_changed_weight (w z : ℝ⟦X⟧) (R : ℝ) (W : ℕ → ℝ)
    (hR : 0 < R) (hW : ∀ n, 0 ≤ W n) (hW₀ : W 0 = 1)
    (hWmul : ∀ i j, W i*W j ≤ W (i+j))
    (hw₀ : PowerSeries.constantCoeff w = 0)
    (hw : ∀ n, |PowerSeries.coeff n w| ≤ R^n*W n)
    (hz : ∀ n, |PowerSeries.coeff n z| ≤ R^n*W n) :
    ∀ n, |PowerSeries.coeff n (z*(1-w*z)⁻¹)| ≤ (4*(2*R))^n*W n := by
  let d := 1-w*z
  have hd₀ : PowerSeries.constantCoeff d = 1 := by
    simp only [d, map_sub, map_one, map_mul, hw₀, zero_mul, sub_zero]
  have hdz (n : ℕ) : |PowerSeries.coeff n d| ≤ (2*R)^n*W n := by
    by_cases hn : n = 0
    · subst n
      simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, hd₀, hW₀, abs_one, pow_zero, one_mul, le_refl]
    · simp only [d, map_sub, PowerSeries.coeff_one, ite_eq_right hn, zero_sub, abs_neg]
      exact jetWeighted_mul w z R W hR.le hW hWmul hw hz n
  have hz' (n : ℕ) : |PowerSeries.coeff n z| ≤ (2*R)^n*W n :=
    (hz n).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le (by linarith) _) (hW n))
  have hmul : (z*d⁻¹)*d = z := by
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [hd₀]), mul_one]
  exact jetQuotient_weight z d (z*d⁻¹) (2*R) W (by positivity) hW hWmul hd₀ hmul hz' hdz

variable {K : Type*} [NormedField K]

theorem jet_forward_change_identity (w p z u v : K) :
    (1-w*p)*(u-(v-w*u)*z) = u-p*v + (w*u-v)*(z*(1-w*p)-p) := by ring

theorem jet_forward_changed_bound {w p z u v : K} {δ U E Z : ℝ}
    (hδ : 0 < δ) (hlarge : δ ≤ ‖1-w*p‖)
    (hfirst : ‖u-p*v‖ ≤ E) (hrow : ‖w*u-v‖ ≤ U)
    (hres : ‖z*(1-w*p)-p‖ ≤ Z) :
    ‖u-(v-w*u)*z‖ ≤ (E+U*Z)/δ := by
  apply (le_div_iff₀ hδ).mpr
  calc
    _ ≤ ‖u-(v-w*u)*z‖*‖1-w*p‖ := mul_le_mul_of_nonneg_left hlarge (norm_nonneg _)
    _ = ‖u-p*v+(w*u-v)*(z*(1-w*p)-p)‖ := by
      rw [← norm_mul, mul_comm (u-(v-w*u)*z), jet_forward_change_identity]
    _ ≤ ‖u-p*v‖+‖(w*u-v)*(z*(1-w*p)-p)‖ := norm_add_le ..
    _ ≤ _ := by
      rw [norm_mul]
      exact add_le_add hfirst (mul_le_mul hrow hres (norm_nonneg _) ((norm_nonneg _).trans hrow))

end Thin
