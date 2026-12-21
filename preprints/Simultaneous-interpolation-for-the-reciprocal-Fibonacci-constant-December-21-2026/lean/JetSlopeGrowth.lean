module

public import JetGrowth
public import JetSlope

@[expose] public section

open scoped PowerSeries BigOperators

namespace Thin

theorem jet_coeff_mul_of_const_one {p q : ℝ⟦X⟧}
    (hq : PowerSeries.constantCoeff q = 1) (n : ℕ) :
    PowerSeries.coeff n (p*q) = PowerSeries.coeff n p +
      ∑ i : Fin n, PowerSeries.coeff (n-(i : ℕ)) q * PowerSeries.coeff i p := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    hq, mul_one, add_comm, Fin.sum_univ_eq_sum_range
      (fun i : ℕ => PowerSeries.coeff (n-i) q * PowerSeries.coeff i p)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

/-- Dividing by a unit series with constant coefficient one preserves
the quadratic weight and increases only the exponential base. -/
theorem jetQuotient_weight (num den w : ℝ⟦X⟧) (R : ℝ) (W : ℕ → ℝ)
    (hR : 0 < R) (hW : ∀ n, 0 ≤ W n)
    (hWmul : ∀ i j, W i * W j ≤ W (i+j))
    (hden0 : PowerSeries.constantCoeff den = 1) (hquot : w*den = num)
    (hNum : ∀ n, |PowerSeries.coeff n num| ≤ R^n*W n)
    (hDen : ∀ n, |PowerSeries.coeff n den| ≤ R^n*W n) :
    ∀ n, |PowerSeries.coeff n w| ≤ (4*R)^n*W n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      have h := congrArg (PowerSeries.coeff 0) hquot
      rw [jet_coeff_mul_of_const_one hden0] at h
      have hh : PowerSeries.coeff 0 w = PowerSeries.coeff 0 num := by simpa using h
      simpa only [hh, pow_zero, one_mul] using hNum 0
    let S := (4*R)^n * W n
    have hS : 0 ≤ S := mul_nonneg (pow_nonneg (by positivity) _) (hW n)
    have heq : PowerSeries.coeff n w =
        PowerSeries.coeff n num -
          ∑ i : Fin n, PowerSeries.coeff (n-(i : ℕ)) den * PowerSeries.coeff i w := by
      have h := congrArg (PowerSeries.coeff n) hquot
      rw [jet_coeff_mul_of_const_one hden0] at h
      linarith
    have hb (i : Fin n) : |PowerSeries.coeff (n-(i : ℕ)) den * PowerSeries.coeff i w|
        ≤ S * (1/4 : ℝ)^(n-(i : ℕ)) := by
      rw [abs_mul]
      have hden : |PowerSeries.coeff (n-(i : ℕ)) den| ≤ R^(n-(i : ℕ))*W (n-(i : ℕ)) := by
        exact hDen _
      have hwi : |PowerSeries.coeff i w| ≤ (4*R)^(i : ℕ)*W i := ih i i.isLt
      have hw₀ := hWmul (n-(i : ℕ)) (i : ℕ)
      rw [Nat.sub_add_cancel i.isLt.le] at hw₀
      calc
        _ ≤ (R^(n-(i : ℕ))*W (n-(i : ℕ))) * ((4*R)^(i : ℕ)*W i) :=
          mul_le_mul hden hwi (abs_nonneg _) (mul_nonneg (pow_nonneg hR.le _) (hW _))
        _ = R^(n-(i : ℕ)) * (4*R)^(i : ℕ) * (W (n-(i : ℕ)) * W i) := by ring
        _ ≤ R^(n-(i : ℕ)) * (4*R)^(i : ℕ) * W n :=
          mul_le_mul_of_nonneg_left hw₀ (by positivity)
        _ = _ := by
          dsimp [S]
          nth_rw 1 [show R = (4*R)*(1/4) by ring]
          rw [mul_pow]
          calc
            _ = ((4*R)^(n-(i : ℕ)) * (4*R)^(i : ℕ)) * W n * (1/4 : ℝ)^(n-(i : ℕ)) := by ring
            _ = _ := by rw [← pow_add, Nat.sub_add_cancel i.isLt.le]
    have hsum := jet_abs_sum_quarter hS _ hb
    have hnum' : |PowerSeries.coeff n num| ≤ S/4 := by
      have hb' : (1/4 : ℝ)^n ≤ 1/4 := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        rw [pow_succ]
        apply mul_le_of_le_one_left (by norm_num)
        exact pow_le_one₀ (by norm_num) (by norm_num)
      calc
        _ ≤ R^n*W n := hNum n
        _ = S*(1/4 : ℝ)^n := by
          dsimp [S]
          nth_rw 1 [show R = (4*R)*(1/4) by ring]
          rw [mul_pow]
          ring
        _ ≤ _ := by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hb' hS
    change |PowerSeries.coeff n w| ≤ S
    rw [heq]
    have h := abs_add_le (PowerSeries.coeff n num)
      (-(∑ i : Fin n, PowerSeries.coeff (n-(i : ℕ)) den * PowerSeries.coeff i w))
    rw [← sub_eq_add_neg, abs_neg] at h
    linarith only [h, hsum, hnum', hS]

theorem jetSlope_weight (q : ℝ) (a b c : ℝ⟦X⟧) (R : ℝ) (W : ℕ → ℝ)
    (hR : 0 < R) (hW : ∀ n, 0 ≤ W n)
    (hWmul : ∀ i j, W i * W j ≤ W (i+j))
    (hLift : ∀ n, |(jetLift q a b c n).1| ≤ R^n * W n ∧
      |(jetLift q a b c n).2| ≤ R^n * W n) :
    ∀ n, |PowerSeries.coeff n (jetSlope q a b c)| ≤ (4*R)^n*W n :=
  jetQuotient_weight _ _ _ R W hR hW hWmul (jetDenominator_const q a b c)
    (jetSlope_mul q a b c) (fun n => by simpa only [jetNumerator, PowerSeries.coeff_mk] using (hLift n).1)
    (fun n => by simpa only [jetDenominator, PowerSeries.coeff_mk] using (hLift n).2)

end Thin
