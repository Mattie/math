import OMAStatements.S_mo_83550

namespace OMA.R_mo_83550_R1

open Filter

-- Fixed-exponent Diophantine estimate for the reciprocal of π.
def H1 : Prop := ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
  c * (n : ℝ) ^ (-1 - (1 / 2 : ℝ)) ≤
    |(n : ℝ) / Real.pi - (round ((n : ℝ) / Real.pi) : ℝ)|

-- The sine chord bound, translated to every period.
def H2 : Prop := ∀ x : ℝ, 2 * |x - (round x : ℝ)| ≤ |Real.sin (Real.pi * x)|

theorem main : H1 → H2 → type_of% @OMA.S_mo_83550.main := by
  rintro ⟨c, hc, hb⟩ hs
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  apply tendsto_atTop_mono' atTop ?_ (hpow.const_mul_atTop (show 0 < 2 * c by positivity))
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsin := hs ((n : ℝ) / Real.pi)
  rw [show Real.pi * ((n : ℝ) / Real.pi) = n by field_simp] at hsin
  have h := (mul_le_mul_of_nonneg_left (hb n hn) (by norm_num : (0 : ℝ) ≤ 2)).trans hsin
  have hp : (n : ℝ) ^ 2 * (n : ℝ) ^ (-1 - (1 / 2 : ℝ)) = (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hnR]
    norm_num
  calc
    (2 * c) * (n : ℝ) ^ (1 / 2 : ℝ) =
        (n : ℝ) ^ 2 * (2 * (c * (n : ℝ) ^ (-1 - (1 / 2 : ℝ)))) := by rw [← hp]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)

end OMA.R_mo_83550_R1
