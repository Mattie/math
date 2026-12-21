module

public import JetEval
public import JetRates
public import JetResidual
public import ThinEnds

@[expose] public section

open Polynomial
open scoped PowerSeries BigOperators

namespace Thin

variable {K : Type*} [NormedField K]

noncomputable def scaledCoeff (r : ℝ) (p : K[X]) (n : ℕ) : ℝ :=
  ‖p.coeff n‖ * r^n

theorem scaledCoeff_nonneg {r : ℝ} (hr : 0 ≤ r) (p : K[X]) (n : ℕ) :
    0 ≤ scaledCoeff r p n := mul_nonneg (norm_nonneg _) (pow_nonneg hr _)

theorem scaledCoeff_add_le {r : ℝ} (hr : 0 ≤ r) (p q : K[X]) (n : ℕ) :
    scaledCoeff r (p+q) n ≤ scaledCoeff r p n+scaledCoeff r q n := by
  simp only [scaledCoeff, coeff_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le ..) (pow_nonneg hr _)

theorem scaledCoeff_sub_le {r : ℝ} (hr : 0 ≤ r) (p q : K[X]) (n : ℕ) :
    scaledCoeff r (p-q) n ≤ scaledCoeff r p n+scaledCoeff r q n := by
  simp only [scaledCoeff, coeff_sub, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_sub_le ..) (pow_nonneg hr _)

theorem scaledCoeff_mul_le {r M N : ℝ} (hr : 0 ≤ r) (_hN : 0 ≤ N)
    (p q : K[X]) (n : ℕ) (hp : ∀ i ≤ n, scaledCoeff r p i ≤ M)
    (hq : ∀ i ≤ n, scaledCoeff r q i ≤ N) :
    scaledCoeff r (p*q) n ≤ (n+1)*M*N := by
  rw [scaledCoeff, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr _)).trans ?_
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), M*N := by
      apply Finset.sum_le_sum
      intro i hi
      have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [norm_mul]
      have heq : r^n = r^i * r^(n-i) := by rw [← pow_add, Nat.add_sub_of_le hin]
      rw [heq]
      calc
        _ = scaledCoeff r p i * scaledCoeff r q (n-i) := by unfold scaledCoeff; ring
        _ ≤ _ := mul_le_mul (hp i hin) (hq _ (Nat.sub_le ..))
          (scaledCoeff_nonneg hr q _) (by
            have : 0 ≤ M := (scaledCoeff_nonneg hr p i).trans (hp i hin)
            exact this)
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]; ring

theorem polynomial_eval_tail {p : K[X]} {x : K} {r M : ℝ} {k : ℕ}
    (hr : 0 < r) (hx : ‖x‖ ≤ r) (hM : 0 ≤ M)
    (hcoeff : ∀ i ≤ p.natDegree, scaledCoeff r p i ≤ M)
    (hzero : X^k ∣ p) :
    ‖p.eval x‖ ≤ (p.natDegree+1)*M*(‖x‖/r)^k := by
  let u := ‖x‖/r
  have hu0 : 0 ≤ u := div_nonneg (norm_nonneg x) hr.le
  have hu1 : u ≤ 1 := (div_le_one hr).mpr hx
  rw [eval_eq_sum_range]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (p.natDegree+1), M*u^k := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hk : k ≤ i
      · have hdegi := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        rw [norm_mul, norm_pow]
        have heq : ‖x‖ = r*u := by dsimp [u]; rw [mul_comm, div_mul_cancel₀ _ hr.ne']
        rw [heq, mul_pow, ← mul_assoc]
        change scaledCoeff r p i*u^i ≤ _
        have hupow : u^i ≤ u^k := by
          have e : i = k+(i-k) := by omega
          rw [e, pow_add]
          exact mul_le_of_le_one_right (pow_nonneg hu0 _) (pow_le_one₀ hu0 hu1)
        exact mul_le_mul (hcoeff i hdegi) hupow (pow_nonneg hu0 _) hM
      · rw [X_pow_dvd_iff.mp hzero i (lt_of_not_ge hk), zero_mul, norm_zero]
        positivity
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one, mul_assoc, u]

/-- The least-term truncation has bounded scaled coefficients at an
auxiliary radius. The quadratic exponent is absorbed by a geometric
factor using only the truncation depth. -/
theorem scaledCoeff_trunc_quad {w : K⟦X⟧} {φ R r s : ℝ} {D k : ℕ}
    (hφ : 1 ≤ φ) (hR : 0 ≤ R) (hr : 0 ≤ r) (hD : 0 < D)
    (hk : (k : ℝ) ≤ (D : ℝ)*s/2) (hradius : R*φ^(s/2)*r ≤ 1)
    (hw : ∀ i, ‖PowerSeries.coeff i w‖ ≤ R^i*jetQuadraticWeight φ D i) :
    ∀ n, scaledCoeff r (w.trunc k) n ≤ 1 := by
  intro n
  rw [scaledCoeff, PowerSeries.coeff_trunc]
  by_cases hn : n < k
  · rw [ite_eq_left hn]
    have hDr : 0 < (D : ℝ) := by exact_mod_cast hD
    have hn' : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hn.le
    have hwgt : jetQuadraticWeight φ D n ≤ (φ^(s/2))^n := by
      rw [jetQuadraticWeight, ← Real.rpow_natCast (φ^(s/2)) n, ← Real.rpow_mul (zero_le_one.trans hφ)]
      apply Real.rpow_le_rpow_of_exponent_le hφ
      apply (div_le_iff₀ hDr).mpr
      have hmul := mul_le_mul_of_nonneg_left (hn'.trans hk) (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
      nlinarith only [hmul]
    calc
      _ ≤ (R^n*jetQuadraticWeight φ D n)*r^n :=
        mul_le_mul_of_nonneg_right (hw n) (pow_nonneg hr _)
      _ ≤ (R^n*(φ^(s/2))^n)*r^n := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hwgt (pow_nonneg hR _)) (pow_nonneg hr _)
      _ = (R*φ^(s/2)*r)^n := by rw [mul_pow, mul_pow]
      _ ≤ 1 := pow_le_one₀ (by positivity) hradius
  · rw [ite_eq_right hn, norm_zero, zero_mul]
    norm_num

theorem scaledCoeff_scaled_argument (r : ℝ) (p : K[X]) (q : K) (n : ℕ) :
    scaledCoeff r (p.comp (C q*X)) n = scaledCoeff (‖q‖*r) p n := by
  rw [scaledCoeff, comp_C_mul_X_coeff, norm_mul, norm_pow, scaledCoeff, mul_pow, mul_assoc]

end Thin
