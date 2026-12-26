import AssemblyMixed

/-! Uniform expansion for the two exponential comparison terms.
The variables y and c are the coefficients of 1/√m and 1/m. -/
namespace PiClose
open PiMixedExponents Real Filter Finset
noncomputable section

theorem exp_bound_three {x : ℝ} (h : |x| ≤ 1) :
    |exp x - (1 + x + x^2/2)| ≤ |x|^3 := by
  have hh := exp_bound h (n := 3) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh
  exact hh.trans (by nlinarith [pow_nonneg (abs_nonneg x) 3])

/-- Complete the second order expansion before taking any limits. -/
theorem exp_taylor_finite {L y c t : ℝ} (ht : 1 ≤ t)
    (hL : 0 ≤ L) (hy : |y| ≤ L) (hc : |c| ≤ L) (h : 2*L ≤ t) :
    |t^2 * (exp (y/t + c/t^2) - 1 - y/t) - (c + y^2/2)| ≤
      ((2*L)^3 + 2*L^2) / t := by
  have hp : 0 < t := by linarith
  let x := y/t + c/t^2
  have hx : |x| ≤ 2*L/t := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_div,abs_of_pos hp,abs_of_pos (by positivity : 0 < t^2)]
    calc
      _ ≤ L/t + L/t := by gcongr; nlinarith
      _ = _ := by ring
  have hx' : |x| ≤ 1 := hx.trans ((div_le_iff₀ hp).mpr (by linarith))
  have he : |t^2 * (exp x - (1+x+x^2/2))| ≤ (2*L)^3 / t := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hu := (exp_bound_three hx').trans (pow_le_pow_left₀ (abs_nonneg x) hx 3)
    calc
      _ ≤ t^2 * (2*L/t)^3 := mul_le_mul_of_nonneg_left hu (sq_nonneg _)
      _ = _ := by field_simp
  have hd : |y*c/t + c^2/(2*t^2)| ≤ 2*L^2/t := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_mul,abs_of_pos hp,abs_of_nonneg (by positivity : 0 ≤ c^2/(2*t^2))]
    calc
      _ ≤ L*L/t + L^2/t := by
        apply add_le_add
        · gcongr
        · rw [← sq_abs c]; gcongr; nlinarith
      _ = _ := by ring
  rw [show t^2 * (exp (y/t+c/t^2) - 1 - y/t) - (c+y^2/2) =
    t^2 * (exp x - (1+x+x^2/2)) + (y*c/t+c^2/(2*t^2)) by
      dsimp [x]; field_simp;ring, add_div]
  exact (abs_add_le _ _).trans (add_le_add he hd)

theorem exp_taylor_uniform {L η : ℝ} (hL : 0 ≤ L) (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ y c : ℝ, |y| ≤ L → |c| ≤ L →
      |(m:ℝ) * (exp (y/√m + c/m) - 1 - y/√m) - (c + y^2/2)| ≤ η := by
  have htop : Tendsto (fun m : ℕ => √(m:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [htop.eventually (eventually_ge_atTop 1),
    htop.eventually (eventually_ge_atTop (2*L)),
    (htop.const_div_atTop ((2*L)^3 + 2*L^2)).eventually_lt_const hη]
    with m ht h hu y c hy hc
  simpa only [sq_sqrt (Nat.cast_nonneg m)] using
    (exp_taylor_finite ht hL hy hc h).trans hu.le

#print axioms exp_taylor_uniform
end
end PiClose
