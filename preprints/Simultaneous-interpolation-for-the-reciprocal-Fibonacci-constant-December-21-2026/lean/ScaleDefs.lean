module

public import Spacing

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciSpacing Filter
open scoped goldenRatio Topology

namespace FibFrame.Gates
def jetLength (n : ℕ) := ⌊(Numeric.j:ℝ)*(n:ℝ)⌋₊
def baseLog (x : ℝ) := Real.log x / Real.log φ
def score (n : ℕ) (x : ℝ) := Real.log x / (2*(n:ℝ)^3*Real.log φ)
def targetScale : ℝ := (Numeric.H:ℝ) + (Numeric.E:ℝ) + (Numeric.j:ℝ)
def goodTest (n : ℕ) (u v : ℤ) : Prop :=
  0 < v ∧ |sumFib-(u:ℝ)/(v:ℝ)| < (v:ℝ)^(-(Numeric.ν:ℝ)) ∧
  targetScale*(n:ℝ)^2 ≤ (Numeric.ν:ℝ) * baseLog v ∧
  (Numeric.ν:ℝ) * baseLog v < targetScale*((n:ℝ)+1)^2

theorem target_pos : 0 < targetScale := by
  norm_num [targetScale,Numeric.H,Numeric.E,Numeric.j]
theorem large_exp : 2 < (Numeric.ν:ℝ) := by norm_num [Numeric.ν]
theorem logφ_pos : 0 < Real.log φ := Real.log_pos Real.one_lt_goldenRatio

theorem jetLength_le (n : ℕ) : jetLength n ≤ n := by
  apply Nat.floor_le_of_le
  exact mul_le_of_le_one_left (Nat.cast_nonneg _)
    (by norm_num [Numeric.j])

theorem jetLength_bound (n : ℕ) :
    (jetLength n:ℝ) ≤ (Numeric.j:ℝ)*(n:ℝ) ∧
      (Numeric.j:ℝ)*(n:ℝ) < (jetLength n:ℝ)+1 :=
  ⟨Nat.floor_le (mul_nonneg (by norm_num [Numeric.j]) (Nat.cast_nonneg _)),
    Nat.lt_floor_add_one _⟩

theorem score_pos {n : ℕ} (hn : 0 < n) : 0 < 2*(n:ℝ)^3*Real.log φ := by
  have := logφ_pos
  positivity

theorem score_mul (n : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    score n (x*y) = score n x + score n y := by
  rw [score,Real.log_mul hx.ne' hy.ne',add_div]
  rfl

theorem score_le {n : ℕ} {x y : ℝ} (hn : 0 < n) (hx : 0 < x) (h : x ≤ y) :
    score n x ≤ score n y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx h) (score_pos hn).le

end FibFrame.Gates
