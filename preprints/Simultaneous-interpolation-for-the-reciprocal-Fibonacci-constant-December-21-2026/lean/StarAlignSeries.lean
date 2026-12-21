module

public import StarAlignTelescope
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open Metric Filter Set
open scoped Topology BigOperators

noncomputable section

namespace FibFrame.Packed

def starStep (x q y : ℂ) (r : ℕ) : ℂ :=
  x*y * ((1-q^(r+1)*y^12)*(1-q^(r+1)*y^14)) /
    ((1-q^(r+1))*(1-q^(r+2)*y^28))

def starTerm (x q y : ℂ) : ℕ → ℂ
  | 0 => 1
  | r+1 => starStep x q y r * starTerm x q y r

def starOther (x q y : ℂ) (r : ℕ) : ℂ :=
  starTerm x q y r * ((1-q^(r+1)*y^14)/(1-q^(r+2)*y^28))

def starSum (x q y : ℂ) : ℂ := ∑' r, starTerm x q y r
def starOtherSum (x q y : ℂ) : ℂ := ∑' r, starOther x q y r

private theorem star_norm_product {a y : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (ha : ‖a‖ ≤ δ) (hy : ‖y‖ ≤ 1) (k : ℕ) : ‖a*y^k‖ ≤ δ := by
  rw [norm_mul, norm_pow]
  exact (mul_le_mul ha (pow_le_one₀ (norm_nonneg _) hy) (pow_nonneg (norm_nonneg _) _) hδ).trans_eq
    (mul_one _)

private theorem star_norm_one_sub {z : ℂ} {δ : ℝ} (hz : ‖z‖ ≤ δ) :
    1-δ ≤ ‖1-z‖ ∧ ‖1-z‖ ≤ 1+δ := by
  constructor
  · have h := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one] at h
    linarith
  · have h := norm_sub_le (1 : ℂ) z
    rw [norm_one] at h
    linarith

private theorem star_step_bound {x q y : ℂ} {δ : ℝ} {r : ℕ}
    (hx : ‖x‖ ≤ 2/3) (hy : ‖y‖ ≤ 1) (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hq₁ : ‖q^(r+1)‖ ≤ δ) (hq₂ : ‖q^(r+2)‖ ≤ δ) :
    ‖starStep x q y r‖ ≤ (2/3)*(1+δ)^2/(1-δ)^2 := by
  have hpos : 0 < 1-δ := sub_pos.mpr hδ'
  unfold starStep
  simp only [norm_div,norm_mul]
  apply div_le_div_of_nonneg_right _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) |>.trans
    (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hpos) _)
  · have hxy := mul_le_mul hx hy (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2/3)
    rw [mul_one] at hxy
    have h₁ := (star_norm_one_sub (star_norm_product hδ hq₁ hy 12)).2
    have h₂ := (star_norm_one_sub (star_norm_product hδ hq₁ hy 14)).2
    rw [pow_two]
    exact mul_le_mul hxy (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)) (by positivity) (by norm_num)
  · rw [pow_two]
    exact mul_le_mul (star_norm_one_sub hq₁).1
      (star_norm_one_sub (star_norm_product hδ hq₂ hy 28)).1 hpos.le (norm_nonneg _)

private theorem star_qpow_bound {q : ℂ} (hq : ‖q‖ ≤ 1/2) (r : ℕ) :
    ‖q^r‖ ≤ (1/2 : ℝ)^r := by
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hq _

private theorem star_qpow_bound_one {q : ℂ} (hq : ‖q‖ ≤ 1/2) {r : ℕ} (hr : 1 ≤ r) :
    ‖q^r‖ ≤ 1/2 := by
  refine (star_qpow_bound hq r).trans ?_
  simpa only [pow_one] using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) ≤ 1) hr

theorem star_term_geom {x q y : ℂ} (hx : ‖x‖ ≤ 2/3) (hq : ‖q‖ ≤ 1/2) (hy : ‖y‖ ≤ 1) :
    ∀ r, ‖starTerm x q y r‖ ≤ 1024*(9/10 : ℝ)^r := by
  have hs (r : ℕ) : ‖starStep x q y r‖ ≤ 8 := by
    have hp₁ := star_qpow_bound_one hq (by omega : 1 ≤ r+1)
    have hp₂ := star_qpow_bound_one hq (by omega : 1 ≤ r+2)
    exact (star_step_bound hx hy (by norm_num) (show (1/2:ℝ) < 1 by norm_num) hp₁ hp₂).trans (by norm_num)
  have hs' (r : ℕ) (hr : 3 ≤ r) : ‖starStep x q y r‖ ≤ 9/10 := by
    have hp (k : ℕ) (hk : 4 ≤ k) : ‖q^k‖ ≤ 1/16 := by
      refine (star_qpow_bound hq k).trans ?_
      calc
        (1/2 : ℝ)^k ≤ (1/2 : ℝ)^4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
        _ = 1/16 := by norm_num
    exact (star_step_bound hx hy (by norm_num) (show (1/16:ℝ) < 1 by norm_num)
      (hp (r+1) (by omega)) (hp (r+2) (by omega))).trans (by norm_num)
  have hb (r : ℕ) : ‖starTerm x q y r‖ ≤ (8:ℝ)^r := by
    induction r with
    | zero => norm_num [starTerm]
    | succ r h => simpa only [starTerm,norm_mul,pow_succ'] using
        mul_le_mul (hs r) h (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 8)
  intro r
  induction r with
  | zero => norm_num [starTerm]
  | succ r ih =>
    by_cases hr : 3 ≤ r
    · calc
        ‖starTerm x q y (r+1)‖ ≤ (9/10 : ℝ)*(1024*(9/10 : ℝ)^r) := by
          rw [starTerm,norm_mul]
          exact mul_le_mul (hs' r hr) ih (norm_nonneg _) (by norm_num)
        _ = 1024*(9/10 : ℝ)^(r+1) := by rw [pow_succ]; ring
    · interval_cases r <;> exact (hb _).trans (by norm_num)

theorem star_other_geom {x q y : ℂ} (hx : ‖x‖ ≤ 2/3) (hq : ‖q‖ ≤ 1/2) (hy : ‖y‖ ≤ 1)
    (r : ℕ) : ‖starOther x q y r‖ ≤ 3072*(9/10 : ℝ)^r := by
  have h₁ := (star_norm_one_sub (star_norm_product (by norm_num)
    (star_qpow_bound_one hq (by omega : 1 ≤ r+1)) hy 14)).2
  have h₂ := (star_norm_one_sub (star_norm_product (by norm_num)
    (star_qpow_bound_one hq (by omega : 1 ≤ r+2)) hy 28)).1
  have hd : 0 < ‖1-q^(r+2)*y^28‖ := lt_of_lt_of_le (by norm_num) h₂
  have h : ‖(1-q^(r+1)*y^14)/(1-q^(r+2)*y^28)‖ ≤ 3 := by
    rw [norm_div,div_le_iff₀ hd]
    linarith
  calc
    ‖starOther x q y r‖ ≤ (1024*(9/10 : ℝ)^r)*3 := by
      rw [starOther,norm_mul]
      exact mul_le_mul (star_term_geom hx hq hy r) h (norm_nonneg _) (by positivity)
    _ = 3072*(9/10 : ℝ)^r := by ring

theorem star_factor_ne {q y : ℂ} (hq : ‖q‖ ≤ 1/2) (hy : ‖y‖ ≤ 1)
    {r : ℕ} (hr : 1 ≤ r) (k : ℕ) : 1-q^r*y^k ≠ 0 := by
  apply norm_pos_iff.mp
  exact lt_of_lt_of_le (by norm_num) (star_norm_one_sub (star_norm_product
    (by norm_num : (0:ℝ) ≤ 1/2) (star_qpow_bound_one hq hr) hy k)).1

theorem star_step_differentiable (x : ℂ) {q : ℂ} (hq : ‖q‖ ≤ 1/2) (r : ℕ) :
    DifferentiableOn ℂ (fun y => starStep x q y r) (ball 0 1) := by
  unfold starStep
  apply DifferentiableOn.fun_div (by fun_prop) (by fun_prop)
  intro y hy
  have hy' : ‖y‖ ≤ 1 := (mem_ball_zero_iff.mp hy).le
  refine mul_ne_zero ?_ (star_factor_ne hq hy' (by omega : 1 ≤ r+2) 28)
  simpa using star_factor_ne hq (by norm_num : ‖(1:ℂ)‖ ≤ 1) (by omega : 1 ≤ r+1) 1

theorem star_term_differentiable (x : ℂ) {q : ℂ} (hq : ‖q‖ ≤ 1/2) (r : ℕ) :
    DifferentiableOn ℂ (fun y => starTerm x q y r) (ball 0 1) := by
  induction r with
  | zero => simp only [starTerm]; fun_prop
  | succ r ih => simpa only [starTerm] using (star_step_differentiable x hq r).fun_mul ih

theorem star_other_differentiable (x : ℂ) {q : ℂ} (hq : ‖q‖ ≤ 1/2) (r : ℕ) :
    DifferentiableOn ℂ (fun y => starOther x q y r) (ball 0 1) := by
  unfold starOther
  apply (star_term_differentiable x hq r).fun_mul
  apply DifferentiableOn.fun_div (by fun_prop) (by fun_prop)
  intro y hy
  exact star_factor_ne hq (mem_ball_zero_iff.mp hy).le (by omega : 1 ≤ r+2) 28

theorem star_sum_differentiable {x q : ℂ} (hx : ‖x‖ ≤ 2/3) (hq : ‖q‖ ≤ 1/2) :
    DifferentiableOn ℂ (starSum x q) (ball 0 1) := by
  apply Complex.differentiableOn_tsum_of_summable_norm
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (9/10:ℝ) < 1)).mul_left 1024)
    (star_term_differentiable x hq) isOpen_ball
  exact fun r _ hy => star_term_geom hx hq (mem_ball_zero_iff.mp hy).le r

theorem star_other_sum_differentiable {x q : ℂ} (hx : ‖x‖ ≤ 2/3) (hq : ‖q‖ ≤ 1/2) :
    DifferentiableOn ℂ (starOtherSum x q) (ball 0 1) := by
  apply Complex.differentiableOn_tsum_of_summable_norm
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (9/10:ℝ) < 1)).mul_left 3072)
    (star_other_differentiable x hq) isOpen_ball
  exact fun r _ hy => star_other_geom hx hq (mem_ball_zero_iff.mp hy).le r

end FibFrame.Packed
