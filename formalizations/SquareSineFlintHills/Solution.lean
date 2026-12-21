module

public import Mathlib
public import SmallDivisors.Tail

open Filter

namespace SquareSine

public theorem limit :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * |Real.sin n|) Filter.atTop Filter.atTop := by
  have ht := SmallDivisors.flint_hills_tail.1.tendsto_atTop_zero
  have hb := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨K, hK⟩ := eventually_atTop.1 hb
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (1 + K),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (b ^ 2))] with n hn hn'
  have hn0 : 0 < n := by omega
  have hs : Real.sin (n : ℝ) ≠ 0 := by
    rw [Real.sin_ne_zero_iff]
    intro k
    by_cases hk : k = 0
    · simpa only [hk, Int.cast_zero, zero_mul, ne_eq, eq_comm, Nat.cast_eq_zero] using hn0.ne'
    · simpa only [Int.cast_natCast] using (irrational_pi.intCast_mul hk).ne_int (n : ℤ)
  have hterm := hK (n - 1) (by omega)
  change 1 / (((↑(1 + (n - 1) : ℕ)) : ℝ) ^ 3 * Real.sin (↑(1 + (n - 1) : ℕ)) ^ 2) < 1 at hterm
  rw [show 1 + (n - 1) = n by omega] at hterm
  have hd : 0 < (n : ℝ) ^ 3 * Real.sin n ^ 2 := by positivity
  have hone := (div_lt_iff₀ hd).1 hterm
  have hsquare : b ^ 2 ≤ ((n : ℝ) ^ 2 * |Real.sin n|) ^ 2 := by
    refine le_trans hn' ?_
    rw [mul_pow, sq_abs]
    nlinarith only [mul_le_mul_of_nonneg_left hone.le (Nat.cast_nonneg (α := ℝ) n)]
  exact le_of_sq_le_sq hsquare (by positivity)

end SquareSine
