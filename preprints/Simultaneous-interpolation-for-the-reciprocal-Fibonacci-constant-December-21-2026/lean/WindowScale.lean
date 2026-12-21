module

public import ScaleDefs

@[expose] public section

/- The analytic scale may be taken integral with an explicit one-step
rounding interval. No reduced-fraction condition is required. -/
set_option autoImplicit false
noncomputable section
open FibonacciSpacing Filter
open scoped goldenRatio Topology
namespace FibFrame.Gates

def scaleSquare (v : ℕ) := (Numeric.ν:ℝ)*baseLog v / targetScale

theorem scaleSquare_top : Tendsto scaleSquare atTop atTop := by
  have hv := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  exact ((hv.atTop_div_const logφ_pos).const_mul_atTop
    (zero_lt_two.trans large_exp)).atTop_div_const target_pos

theorem goodTest_frequently (h : Exceptional sumFib (Numeric.ν:ℝ)) :
    ∃ᶠ n : ℕ in atTop, ∃ u v : ℤ, goodTest n u v := by
  refine frequently_atTop.mpr ?_
  intro N
  obtain ⟨v,⟨u,_,hu⟩,hv,hv0⟩ :=
    (h.and_eventually ((scaleSquare_top.eventually (eventually_ge_atTop ((N:ℝ)^2))).and
      (eventually_gt_atTop (0:ℕ)))).exists
  let s := Real.sqrt (scaleSquare v)
  let n := ⌊s⌋₊
  have hs : s^2 = scaleSquare v := Real.sq_sqrt ((sq_nonneg (N:ℝ)).trans hv)
  have hN : (N:ℝ) ≤ s := by
    have h₁ : 0 ≤ s := Real.sqrt_nonneg _
    nlinarith
  have hn : (n:ℝ) ≤ s := Nat.floor_le (Real.sqrt_nonneg _)
  have hn' : s < (n:ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨n,Nat.le_floor hN,u,v,by exact_mod_cast hv0,?_,?_,?_⟩
  · simpa only [Int.cast_natCast] using hu
  · rw [Int.cast_natCast,mul_comm targetScale,← le_div_iff₀ target_pos]
    change (n:ℝ)^2 ≤ scaleSquare v
    rw [← hs]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2
  · rw [Int.cast_natCast,mul_comm targetScale,← div_lt_iff₀ target_pos]
    change scaleSquare v < ((n:ℝ)+1)^2
    rw [← hs]
    exact pow_lt_pow_left₀ hn' (Real.sqrt_nonneg _) (by decide)

theorem test_size {n : ℕ} {u v : ℤ} (h : goodTest n u v) :
    (v:ℝ) ≤ Real.exp (Real.log φ * (targetScale/(Numeric.ν:ℝ)*((n:ℝ)+1)^2)) := by
  have hp : 0 < (v:ℝ) := by exact_mod_cast h.1
  rw [← Real.log_le_iff_le_exp hp]
  have hv : 0 < (Numeric.ν:ℝ) := zero_lt_two.trans large_exp
  rw [mul_comm (Real.log φ),← div_le_iff₀ logφ_pos, div_mul_eq_mul_div,
    le_div_iff₀ hv,mul_comm _ (Numeric.ν:ℝ)]
  exact h.2.2.2.le

theorem test_error {n : ℕ} {u v : ℤ} (h : goodTest n u v) :
    |sumFib - (u:ℝ)/(v:ℝ)| ≤ Real.exp (Real.log φ * (-targetScale*(n:ℝ)^2)) := by
  have hp : 0 < (v:ℝ) := by exact_mod_cast h.1
  refine h.2.1.le.trans ?_
  rw [Real.rpow_def_of_pos hp,Real.exp_le_exp]
  have hl := h.2.2.1
  rw [baseLog,← mul_div_assoc,le_div_iff₀ logφ_pos] at hl
  linarith

end FibFrame.Gates
