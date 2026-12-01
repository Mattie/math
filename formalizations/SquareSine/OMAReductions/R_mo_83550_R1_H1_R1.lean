import OMAReductions.R_mo_83550_R1

namespace OMA.R_mo_83550_R1_H1_R1

-- One exponent is sufficient. No effective value of Q is needed.
def H1 : Prop := ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q : ℕ), Q ≤ q →
  (q : ℝ) ^ (-(5 / 2 : ℝ)) ≤ |Real.pi - (p : ℝ) / q|

-- The finitely many positive indices below any cutoff have positive distance.
def H2 : Prop := ∀ N : ℕ, ∃ d : ℝ, 0 < d ∧ ∀ n : ℕ, 0 < n → n ≤ N →
  d ≤ |(n : ℝ) / Real.pi - (round ((n : ℝ) / Real.pi) : ℝ)|

theorem main : H1 → H2 → OMA.R_mo_83550_R1.H1 := by
  rintro ⟨Q, hQ, hb⟩ hfin
  let N := 4 * (Q + 1)
  obtain ⟨d, hd, hsmall⟩ := hfin N
  refine ⟨min d (1 / Real.pi), lt_min hd (by positivity), ?_⟩
  intro n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases hs : n ≤ N
  · have hp : (n : ℝ) ^ (-1 - (1/2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
    exact (mul_le_of_le_one_right (le_of_lt (lt_min hd (by positivity))) hp).trans
      ((min_le_left _ _).trans (hsmall n hn hs))
  let z := round ((n : ℝ) / Real.pi)
  have hzlo := sub_half_lt_round ((n : ℝ) / Real.pi)
  have hzhi := round_le_add_half ((n : ℝ) / Real.pi)
  change _ < (z : ℝ) at hzlo
  change (z : ℝ) ≤ _ at hzhi
  have hlarge : (4 : ℝ) * ((Q : ℝ) + 1) < n := by exact_mod_cast (lt_of_not_ge hs : 4 * (Q+1) < n)
  have hlo : (n : ℝ) / 4 ≤ n / Real.pi := div_le_div_of_nonneg_left (by positivity) Real.pi_pos Real.pi_lt_four.le
  have hhi : (n : ℝ) / Real.pi ≤ n / 3 := div_le_div_of_nonneg_left (by positivity) (by norm_num) Real.pi_gt_three.le
  have hzQ : (Q : ℤ) ≤ z := by exact_mod_cast (show (Q : ℝ) ≤ z by linarith)
  have hzN : z ≤ (n : ℤ) := by exact_mod_cast (show (z : ℝ) ≤ n by linarith)
  let q := z.toNat
  have hqz : (q : ℤ) = z := Int.toNat_of_nonneg (by omega)
  have hqQ : Q ≤ q := by omega
  have hqn : (q : ℝ) ≤ n := by exact_mod_cast (show q ≤ n by omega)
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hcast : (q : ℝ) = z := by exact_mod_cast hqz
  have h := hb (n : ℤ) q hqQ
  rw [Int.cast_natCast] at h
  have hscale : (q : ℝ) ^ (-1 - (1/2 : ℝ)) = q * (q : ℝ) ^ (-(5/2 : ℝ)) := by
    rw [show (-1 - (1/2 : ℝ)) = 1 + -(5/2 : ℝ) by norm_num, Real.rpow_add hq, Real.rpow_one]
  have hdist : (q : ℝ) * |Real.pi - (n : ℝ) / q| = Real.pi * |(n : ℝ) / Real.pi - z| := by
    calc
      _ = |(q : ℝ) * (Real.pi - (n : ℝ) / q)| := by rw [abs_mul, abs_of_pos hq]
      _ = |Real.pi * ((z : ℝ) - n / Real.pi)| := by
        congr 1
        rw [← hcast]
        field_simp
      _ = _ := by rw [abs_mul, abs_of_pos Real.pi_pos, abs_sub_comm (z : ℝ)]
  calc
    min d (1 / Real.pi) * (n : ℝ) ^ (-1 - (1/2 : ℝ)) ≤ (1 / Real.pi) * (q : ℝ) ^ (-1 - (1/2 : ℝ)) :=
      mul_le_mul (min_le_right _ _) (Real.rpow_le_rpow_of_nonpos hq hqn (by norm_num)) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [one_div_mul_eq_div, div_le_iff₀ Real.pi_pos, mul_comm _ Real.pi, ← hdist, hscale]
      exact mul_le_mul_of_nonneg_left h hq.le

end OMA.R_mo_83550_R1_H1_R1
