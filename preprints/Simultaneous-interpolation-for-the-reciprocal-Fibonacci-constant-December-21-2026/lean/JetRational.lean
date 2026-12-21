module

public import JetNormalize
public import JetSlopeGrowth

@[expose] public section

open Polynomial
open scoped PowerSeries BigOperators

namespace Thin

private theorem polynomial_coeff_uniform (p : ℝ[X]) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ n, |p.coeff n| ≤ M := by
  let M := 1 + ∑ i ∈ Finset.range (p.natDegree+1), |p.coeff i|
  have hM : 1 ≤ M := by
    dsimp [M]
    have h : 0 ≤ ∑ i ∈ Finset.range (p.natDegree+1), |p.coeff i| :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  refine ⟨M, hM, fun n => ?_⟩
  by_cases hn : n ≤ p.natDegree
  · have hh := Finset.single_le_sum (f := fun i => |p.coeff i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    change |p.coeff n| ≤ 1 + _ 
    linarith
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hn), abs_zero]
    linarith

/-- Coefficients of a regular rational function have a geometric
majorant. The proof uses only the finite denominator recurrence. -/
theorem rational_series_geometric {f : ℝ⟦X⟧} {p d : ℝ[X]} (hd : d.coeff 0 ≠ 0)
    (hfd : f*(d : ℝ⟦X⟧) = (p : ℝ⟦X⟧)) :
    ∃ R : ℝ, 0 < R ∧ ∀ n > 0, |PowerSeries.coeff n f| ≤ R^n := by
  let e := d*C ((d.coeff 0)⁻¹)
  let m := p*C ((d.coeff 0)⁻¹)
  have hfe : f*(e : ℝ⟦X⟧) = (m : ℝ⟦X⟧) := by
    simp only [e, m, Polynomial.coe_mul, ← mul_assoc, hfd]
  have he0 : PowerSeries.constantCoeff (e : ℝ⟦X⟧) = 1 := by
    rw [Polynomial.constantCoeff_coe]
    change (d*C ((d.coeff 0)⁻¹)).coeff 0 = 1
    rw [coeff_mul_C, mul_inv_cancel₀ hd]
  obtain ⟨Me, hMe, he⟩ := polynomial_coeff_uniform e
  obtain ⟨Mm, hMm, hm⟩ := polynomial_coeff_uniform m
  let M := max Me Mm
  let R := 4*M
  let L := max 1 |PowerSeries.coeff 0 f|
  have hM : 1 ≤ M := hMe.trans (le_max_left _ _)
  have hR : 0 < R := by dsimp [R]; positivity
  have hL : 1 ≤ L := le_max_left _ _
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hcoeff (n : ℕ) (hn : 0 < n) :
      |e.coeff n| ≤ (R/4)^n ∧ |m.coeff n| ≤ (R/4)^n := by
    have h : M ≤ (R/4)^n := by
      rw [show R/4=M by dsimp [R]; ring]
      have := pow_le_pow_right₀ hM (Nat.succ_le_of_lt hn)
      simpa only [pow_one] using this
    exact ⟨(he n).trans ((le_max_left _ _).trans h), (hm n).trans ((le_max_right _ _).trans h)⟩
  have hf (n : ℕ) : |PowerSeries.coeff n f| ≤ L*R^n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n = 0
      · subst n
        simpa only [pow_zero, mul_one] using le_max_right (1 : ℝ) |PowerSeries.coeff 0 f|
      let S := L*R^n
      have hS : 0 ≤ S := mul_nonneg hL0 (pow_nonneg hR.le _)
      have hfn : PowerSeries.coeff n f = m.coeff n -
          ∑ i : Fin n, e.coeff (n-(i : ℕ))*PowerSeries.coeff i f := by
        have h := congrArg (PowerSeries.coeff n) hfe
        rw [jet_coeff_mul_of_const_one he0] at h
        simp only [Polynomial.coeff_coe] at h
        linarith only [h]
      have hs (i : Fin n) : |e.coeff (n-(i : ℕ))*PowerSeries.coeff i f| ≤
          S*(1/4 : ℝ)^(n-(i : ℕ)) := by
        rw [abs_mul]
        calc
          _ ≤ (R/4)^(n-(i : ℕ)) * (L*R^(i : ℕ)) :=
            mul_le_mul (hcoeff _ (Nat.sub_pos_of_lt i.isLt)).1 (ih i i.isLt)
              (abs_nonneg _) (by positivity)
          _ = _ := by
            rw [show R/4=R*(1/4) by ring, mul_pow]
            calc
              _ = L*(R^(n-(i : ℕ))*R^(i : ℕ))*(1/4 : ℝ)^(n-(i : ℕ)) := by ring
              _ = _ := by rw [← pow_add, Nat.sub_add_cancel i.isLt.le]
      have hsum := jet_abs_sum_quarter hS _ hs
      have hm' : |m.coeff n| ≤ S/4 := by
        have hpow : (1/4 : ℝ)^n ≤ 1/4 := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
          rw [pow_succ]
          exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
        calc
          _ ≤ (R/4)^n := (hcoeff _ (Nat.pos_of_ne_zero hn)).2
          _ = R^n * (1/4 : ℝ)^n := by rw [show R/4=R*(1/4) by ring, mul_pow]
          _ ≤ R^n*(1/4) := mul_le_mul_of_nonneg_left hpow (pow_nonneg hR.le _)
          _ ≤ _ := by
            have hh := le_mul_of_one_le_left (pow_nonneg hR.le n) hL
            dsimp [S]
            linarith
      rw [hfn]
      have h := abs_add_le (m.coeff n) (-(∑ i : Fin n, e.coeff (n-(i : ℕ))*PowerSeries.coeff i f))
      rw [← sub_eq_add_neg, abs_neg] at h
      change _ ≤ S
      linarith only [h, hsum, hm', hS]
  refine ⟨L*R, mul_pos (lt_of_lt_of_le zero_lt_one hL) hR, fun n hn => (hf n).trans ?_⟩
  have hLn : L ≤ L^n := by
    simpa only [pow_one] using pow_le_pow_right₀ hL (Nat.succ_le_of_lt hn)
  calc
    L*R^n ≤ L^n*R^n := mul_le_mul_of_nonneg_right hLn (pow_nonneg hR.le _)
    _ = (L*R)^n := (mul_pow L R n).symm

theorem transferSeries_geometric (t₀₀ t₀₁ t₁₀ t₁₁ : ℝ[X]) (ht : t₁₁.coeff 0 ≠ 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ k > 0,
      |PowerSeries.coeff k (transferSeriesA t₁₀ t₁₁)| ≤ M^k ∧
      |PowerSeries.coeff k (transferSeriesB t₀₀ t₀₁ t₁₀ t₁₁)| ≤ M^k ∧
      |PowerSeries.coeff k (transferSeriesC t₀₁ t₁₁)| ≤ M^k := by
  let t : ℝ⟦X⟧ := t₁₁
  have ht0 : PowerSeries.constantCoeff t ≠ 0 := by simpa [t, Polynomial.constantCoeff_coe] using ht
  have hInv : t⁻¹*t = 1 := PowerSeries.inv_mul_cancel t ht0
  have ha : transferSeriesA t₁₀ t₁₁ * t = ((-t₁₀ : ℝ[X]) : ℝ⟦X⟧) := by
    simp only [transferSeriesA, Polynomial.coe_neg]
    change (-(t₁₀ : ℝ⟦X⟧)*t⁻¹)*t = _
    rw [mul_assoc, hInv, mul_one]
  have hc : transferSeriesC t₀₁ t₁₁ * t = (t₀₁ : ℝ⟦X⟧) := by
    change ((t₀₁ : ℝ⟦X⟧)*t⁻¹)*t = _
    rw [mul_assoc, hInv, mul_one]
  have hb : transferSeriesB t₀₀ t₀₁ t₁₀ t₁₁ * ((t₁₁^2 : ℝ[X]) : ℝ⟦X⟧) =
      ((t₀₀*t₁₁-t₀₁*t₁₀ : ℝ[X]) : ℝ⟦X⟧) := by
    rw [transferSeriesB, Polynomial.coe_pow]
    change _ * t⁻¹^2 * t^2 = _
    rw [mul_assoc, ← mul_pow, hInv, one_pow, mul_one]
  have hd₂ : (t₁₁^2 : ℝ[X]).coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_pow, ← Polynomial.coeff_zero_eq_eval_zero]
    exact pow_ne_zero _ ht
  obtain ⟨A, hA, hAb⟩ := rational_series_geometric ht ha
  obtain ⟨B, hB, hBb⟩ := rational_series_geometric hd₂ hb
  obtain ⟨C, hC, hCb⟩ := rational_series_geometric ht hc
  let M := max A (max B C)
  have hAm : A ≤ M := le_max_left _ _
  have hBm : B ≤ M := (le_max_left B C).trans (le_max_right _ _)
  have hCm : C ≤ M := (le_max_right B C).trans (le_max_right _ _)
  exact ⟨M, hA.trans_le hAm, fun k hk =>
    ⟨(hAb k hk).trans (pow_le_pow_left₀ hA.le hAm _),
      (hBb k hk).trans (pow_le_pow_left₀ hB.le hBm _),
      (hCb k hk).trans (pow_le_pow_left₀ hC.le hCm _)⟩⟩

end Thin
