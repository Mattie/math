import OAI.NumberTheory.PiExponent.Main
import SmallDivisors.TailBasic

/-!
# Irrationality exponents and the small-divisor estimate

The irrationality exponent is defined using reduced rational approximants.
The tail argument needs a bound for every positive index, including those
that give an unreduced approximation. We account for this explicitly.
-/

namespace SmallDivisors

open OAI.PiExponent

/-- A finite set of exceptional reduced approximants cannot give exceptions
at unbounded unreduced denominators. -/
theorem eventualLowerBound_of_irrationalityExponent_eq_two {α : ℝ}
    (hα : Irrational α) (hμ : irrationalityExponent α = 2) :
    EventualLowerBound α := by
  intro ν hν
  have hB : BddAbove (ApproximationExponents α) := by
    by_contra hh
    have he := Real.sSup_of_not_bddAbove hh
    change sSup (ApproximationExponents α) = 2 at hμ
    linarith
  have hfin : (GoodRationalApproximations α ν).Finite := by
    by_contra hinf
    have hm : ν ∈ ApproximationExponents α := ⟨by linarith, hinf⟩
    have hb := le_csSup hB hm
    change ν ≤ irrationalityExponent α at hb
    linarith
  let exceptions : Set ℚ := GoodRationalApproximations α ν ∪
    {r : ℚ | r.den ≤ 1 ∧ |α - (r : ℝ)| < 1}
  have hfin' : exceptions.Finite :=
    hfin.union (finite_rat_den_le_abs_sub_lt_one α 1)
  obtain ⟨M, hM⟩ := (hfin'.image (fun r : ℚ => |α - (r : ℝ)|⁻¹)).bddAbove
  obtain ⟨Q, hQ⟩ := exists_nat_gt (max M 1)
  have hQ' : 2 ≤ Q := by
    have h : 1 < Q := by
      exact_mod_cast (show (1 : ℝ) < Q from (le_max_right _ _).trans_lt hQ)
    omega
  refine ⟨Q, hQ', ?_⟩
  intro p q hq
  let r : ℚ := Rat.divInt p (q : ℤ)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hr : (r : ℝ) = (p : ℝ) / q := by
    simp only [r, Rat.cast_divInt, Int.cast_natCast]
  have hden : r.den ≤ q := by
    have hd : (r.den : ℤ) ∣ (q : ℤ) := Rat.den_dvd p (q : ℤ)
    exact Nat.le_of_dvd (by omega) (by exact_mod_cast hd)
  rw [← hr]
  by_contra! hlt
  have herr : 0 < |α - (r : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (hα.ne_rat r))
  have hpow : (q : ℝ) ^ (-ν) ≤ (q : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hqR (by linarith)
  have hm : r ∈ exceptions := by
    by_cases hd : 2 ≤ r.den
    · exact Or.inl ⟨hd, herr, hlt.trans_le
        (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr r.pos)
          (by exact_mod_cast hden) (by linarith))⟩
    · exact Or.inr ⟨by omega, hlt.trans_le (hpow.trans
        (inv_le_one_of_one_le₀ hqR))⟩
  have hMr : |α - (r : ℝ)|⁻¹ ≤ M := hM ⟨r, hm, rfl⟩
  have hqr : (q : ℝ) < |α - (r : ℝ)|⁻¹ := by
    have he := (lt_inv_comm₀ (lt_of_lt_of_le zero_lt_one hqR) herr).mpr
      (hlt.trans_le hpow)
    exact he
  have hQq : (Q : ℝ) ≤ q := by exact_mod_cast hq
  linarith [le_max_left M 1]

theorem hasPowerLowerBound_of_eventualLowerBound {α : ℝ}
    (hα : Irrational α) (hb : EventualLowerBound α) : HasPowerLowerBound α := by
  intro ε hε
  obtain ⟨Q, hQ, h⟩ := hb (2 + ε) (by linarith)
  obtain ⟨c, hc, _, hc'⟩ := uniform_integerDistance_lower_bound hα
    (ν := 2 + ε) ⟨Q, fun q hq _ p => h p q hq⟩
  refine ⟨c, hc, ?_⟩
  simpa only [show (1 : ℝ) - (2 + ε) = -1 - ε by ring] using hc'

theorem hasPowerLowerBound_of_irrationalityExponent_eq_two {α : ℝ}
    (hα : Irrational α) (hμ : irrationalityExponent α = 2) : HasPowerLowerBound α :=
  hasPowerLowerBound_of_eventualLowerBound hα
    (eventualLowerBound_of_irrationalityExponent_eq_two hα hμ)

/-- At \(n\ge2\), the closest integer to \(n/\pi\) is a positive index
at most \(n\). At \(n=1\) the closest integer is zero. -/
theorem hasPowerLowerBound_inv_pi : HasPowerLowerBound (1 / Real.pi) := by
  have hπ : HasPowerLowerBound Real.pi :=
    hasPowerLowerBound_of_eventualLowerBound irrational_pi pi_eventual_lower_bound
  intro ε hε
  obtain ⟨c, hc, hb⟩ := hπ ε hε
  refine ⟨min c 1 / 4, by positivity, ?_⟩
  intro n hn
  rw [mul_one_div]
  by_cases hn1 : n = 1
  · subst n
    have hp : 0 < 1 / Real.pi := by positivity
    have hhalf : 1 / Real.pi < (1 / 2 : ℝ) := by
      apply (div_lt_div_iff₀ Real.pi_pos (by norm_num)).mpr
      linarith [Real.pi_gt_three]
    have hz : round (1 / Real.pi) = 0 := round_eq_zero_iff.mpr ⟨by linarith, hhalf⟩
    simp only [Nat.cast_one, Real.one_rpow, mul_one, integerDistance, hz,
      Int.cast_zero, sub_zero, abs_of_pos hp]
    exact (div_le_div_of_nonneg_right (min_le_right c 1) (by norm_num)).trans
      (div_le_div_of_nonneg_left zero_le_one Real.pi_pos Real.pi_lt_four.le)
  have hn2 : 2 ≤ n := by omega
  let m := sineGroup n
  have hm : 0 < m := sineGroup_pos hn2
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmle : (m : ℝ) ≤ n := by
    have h := sineGroup_lower hn2
    change 0 < (sineGroup n : ℝ) at hmR
    dsimp [m]
    nlinarith [Real.pi_gt_three]
  have hpow : (n : ℝ) ^ (-1 - ε) ≤ (m : ℝ) ^ (-1 - ε) :=
    Real.rpow_le_rpow_of_nonpos hmR hmle (by linarith)
  have hmul : integerDistance ((m : ℝ) * Real.pi) ≤
      Real.pi * integerDistance ((n : ℝ) / Real.pi) := by
    have hdist := integerDistance_le ((m : ℝ) * Real.pi) (n : ℤ)
    rw [Int.cast_natCast, abs_sub_comm] at hdist
    calc
      _ ≤ |(n : ℝ) - (m : ℝ) * Real.pi| := hdist
      _ = |Real.pi * ((n : ℝ) / Real.pi - m)| := by
        congr 1
        field_simp
      _ = _ := by
        rw [abs_mul, abs_of_pos Real.pi_pos, integerDistance, ← sineGroup_cast]
  calc
    _ ≤ (c / Real.pi) * (m : ℝ) ^ (-1 - ε) := by
      apply mul_le_mul _ hpow (by positivity) (by positivity)
      exact (div_le_div_of_nonneg_right (min_le_left c 1) (by norm_num)).trans
        (div_le_div_of_nonneg_left hc.le Real.pi_pos Real.pi_lt_four.le)
    _ = (c * (m : ℝ) ^ (-1 - ε)) / Real.pi := by ring
    _ ≤ _ := (div_le_iff₀ Real.pi_pos).mpr (by
      rw [mul_comm (integerDistance _)]
      exact (hb m hm).trans hmul)

end SmallDivisors
