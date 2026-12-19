module

public import SmallDivisors.TailExponent
public import SmallDivisors.TailLower
public import SmallDivisors.TailTransfer
public import SmallDivisors.TailUpper
public import SmallDivisors.PiFrequency

@[expose] public section

/-!
# Two-sided Flint Hills and Cookson Hills tails

The general result covers all positive divisor powers and rational phases.
Both classical series use the frequency one over pi and divisor power two.
The phase is zero for Flint Hills and one half for Cookson Hills.
-/

namespace SmallDivisors

/-- The spacing and rational-grid arguments give matching powers of the
cutoff, with arbitrarily small losses on both sides. -/
theorem distance_hasTwoSidedTail {α : ℝ} (hα : HasPowerLowerBound α)
    (β : ℚ) {s t : ℝ} (ht : 0 < t) (hs : max 1 t < s) :
    HasTwoSidedTail (distanceTerm α β s t) (max 1 t - s) := by
  have hS := distanceTerm_summable hα β hs
  refine ⟨hS.comp_injective (show Function.Injective (fun k : ℕ => 1 + k) by
    intro a b hab
    exact Nat.add_left_cancel hab), ?_⟩
  intro ε hε
  have hs0 : 0 < s := zero_lt_one.trans_le (le_max_left 1 t) |>.trans hs
  obtain ⟨c, hc, hlow⟩ := distance_tail_lower hα β hs0 ht hS hε
  obtain ⟨C, hC, hupp⟩ := distanceTail_upper hα β hs hε
  exact ⟨c, C, hc, hC, fun N hN => ⟨hlow N hN, (hupp N hN).2⟩⟩

/-- Power-law tails for rationally shifted sine series with an exponent-two
frequency. The definition of the tail includes convergence and quantifies
over every positive integer cutoff. -/
theorem sine_hasTwoSidedTail_of_irrationalityExponent_eq_two {α : ℝ}
    (hα : Irrational α) (hμ : OAI.PiExponent.irrationalityExponent α = 2)
    (β : ℚ) {s t : ℝ} (ht : 0 < t) (hs : max 1 t < s) :
    HasTwoSidedTail (sineTerm α β s t) (max 1 t - s) := by
  have h := hasPowerLowerBound_of_irrationalityExponent_eq_two hα hμ
  exact sine_hasTwoSidedTail_of_distance h β s ht (distance_hasTwoSidedTail h β ht hs)

private theorem sine_term_pi_phase_zero (n : ℕ) :
    sineTerm (1 / Real.pi) 0 3 2 n = 1 / ((n : ℝ) ^ 3 * Real.sin n ^ 2) := by
  have hphase : Real.pi * ((n : ℝ) * (1 / Real.pi) - ((0 : ℚ) : ℝ)) = n := by
    push_cast
    field_simp
    ring
  rw [sineTerm, hphase, Real.rpow_neg (Nat.cast_nonneg n),
    Real.rpow_neg (abs_nonneg _), Real.rpow_two]
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs,
    one_div, mul_inv_rev, mul_comm]

private theorem sine_term_pi_phase_half (n : ℕ) :
    sineTerm (1 / Real.pi) (1 / 2) 3 2 n = 1 / ((n : ℝ) ^ 3 * Real.cos n ^ 2) := by
  have hphase : Real.pi * ((n : ℝ) * (1 / Real.pi) - ((1 / 2 : ℚ) : ℝ)) =
      (n : ℝ) - Real.pi / 2 := by
    push_cast
    field_simp
  rw [sineTerm, hphase, Real.sin_sub_pi_div_two, abs_neg, Real.rpow_neg (Nat.cast_nonneg n),
    Real.rpow_neg (abs_nonneg _), Real.rpow_two]
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs,
    one_div, mul_inv_rev, mul_comm]

theorem flint_hills_tail :
    HasTwoSidedTail (fun n : ℕ => 1 / ((n : ℝ) ^ 3 * Real.sin n ^ 2)) (-1) := by
  have h := sine_hasTwoSidedTail_of_distance hasPowerLowerBound_inv_pi 0 3
    (show (0 : ℝ) < 2 by norm_num)
    (distance_hasTwoSidedTail hasPowerLowerBound_inv_pi 0
      (show (0 : ℝ) < 2 by norm_num) (show max (1 : ℝ) 2 < 3 by norm_num))
  have he : max (1 : ℝ) 2 - 3 = -1 := by norm_num
  rwa [he, show sineTerm (1 / Real.pi) 0 3 2 = _ from funext sine_term_pi_phase_zero] at h

theorem cookson_hills_tail :
    HasTwoSidedTail (fun n : ℕ => 1 / ((n : ℝ) ^ 3 * Real.cos n ^ 2)) (-1) := by
  have h := sine_hasTwoSidedTail_of_distance hasPowerLowerBound_inv_pi (1 / 2) 3
    (show (0 : ℝ) < 2 by norm_num)
    (distance_hasTwoSidedTail hasPowerLowerBound_inv_pi (1 / 2)
      (show (0 : ℝ) < 2 by norm_num) (show max (1 : ℝ) 2 < 3 by norm_num))
  have he : max (1 : ℝ) 2 - 3 = -1 := by norm_num
  rwa [he, show sineTerm (1 / Real.pi) (1 / 2) 3 2 = _ from funext sine_term_pi_phase_half] at h

#print axioms sine_hasTwoSidedTail_of_irrationalityExponent_eq_two
#print axioms flint_hills_tail
#print axioms cookson_hills_tail

end SmallDivisors
