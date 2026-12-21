module

public import StarAlignOrbit

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open Filter Metric Finset
open scoped Topology goldenRatio

noncomputable section

namespace FibFrame.Packed

private theorem starSmallStep {y : ℂ} (hy : ‖y‖ ≤ 1/3) (r : ℕ) :
    ‖starStep starX starQ y r‖ ≤ 12/25 := by
  have hq (k : ℕ) (hk : 1 ≤ k) : ‖starQ^k‖ ≤ 1/2 := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) starQ_le k).trans
      (by simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) hk)
  have hv (k l : ℕ) (hk : 1 ≤ k) (hl : 3 ≤ l) : ‖starQ^k*y^l‖ ≤ 1/54 := by
    rw [norm_mul,norm_pow y l]
    have hp : ‖y‖^l ≤ 1/27 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hy l).trans ?_
      exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num : (1/3:ℝ) ≤ 1) hl).trans_eq
        (by norm_num)
    exact (mul_le_mul (hq k hk) hp (pow_nonneg (norm_nonneg _) _) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by norm_num)
  have hl (a : ℂ) (d : ℝ) (h : ‖a‖ ≤ d) : 1-d ≤ ‖1-a‖ := by
    have hh := norm_sub_norm_le (1:ℂ) a
    rw [norm_one] at hh
    linarith
  have hu (a : ℂ) (d : ℝ) (h : ‖a‖ ≤ d) : ‖1-a‖ ≤ 1+d := by
    have hh := norm_sub_le (1:ℂ) a
    rw [norm_one] at hh
    linarith
  have hu₁ := hu _ _ (hv (r+1) 12 (by omega) (by decide))
  have hu₂ := hu _ _ (hv (r+1) 14 (by omega) (by decide))
  have hl₁ := hl _ _ (hq (r+1) (by omega))
  have hl₂ := hl _ _ (hv (r+2) 28 (by omega) (by decide))
  have hxy := mul_le_mul starX_le hy (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2/3)
  simp only [starStep,norm_div,norm_mul]
  calc
    _ ≤ (2/3 : ℝ)*(1/3)*((1+1/54)*(1+1/54))/((1-1/2)*(1-1/54)) := by
      have hd : 0 < (1-1/2 : ℝ)*(1-1/54) := by norm_num
      have hdd := mul_le_mul hl₁ hl₂ (by norm_num : (0:ℝ) ≤ 1-1/54) (norm_nonneg _)
      exact div_le_div₀ (by positivity)
        (mul_le_mul hxy (mul_le_mul hu₁ hu₂ (norm_nonneg _) (by positivity)) (by positivity) (by positivity)) hd hdd
    _ ≤ _ := by norm_num

theorem starA_ne_small {y : ℂ} (hy : ‖y‖ ≤ 1/3) : starA y ≠ 0 := by
  have hgeom (r : ℕ) : ‖starTerm starX starQ y r‖ ≤ (12/25 : ℝ)^r := by
    induction r with
    | zero => simp [starTerm]
    | succ r ih =>
      rw [starTerm,norm_mul,pow_succ']
      exact mul_le_mul (starSmallStep hy r) ih (norm_nonneg _) (by norm_num)
  have hu : Summable (fun r : ℕ => (12/25 : ℝ)^r) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hs : Summable (fun r : ℕ => ‖starTerm starX starQ y r‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hgeom hu
  have hs' : Summable (fun r : ℕ => ‖starTerm starX starQ y (r+1)‖) :=
    (summable_nat_add_iff (f := fun r : ℕ => ‖starTerm starX starQ y r‖) 1).mpr hs
  have hu' : Summable (fun r : ℕ => (12/25 : ℝ)^(r+1)) :=
    (summable_nat_add_iff (f := fun r : ℕ => (12/25 : ℝ)^r) 1).mpr hu
  have htail : ‖∑' r : ℕ, starTerm starX starQ y (r+1)‖ ≤ 12/13 := by
    refine (norm_tsum_le_tsum_norm hs').trans ?_
    refine (hs'.tsum_le_tsum (fun r => hgeom (r+1)) hu').trans ?_
    simp only [pow_succ,tsum_mul_right,tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 12/25)
      (by norm_num : (12/25:ℝ) < 1)]
    norm_num
  intro hz
  unfold starA starSum at hz
  rw [← hs.of_norm.sum_add_tsum_nat_add 1, sum_range_one, starTerm] at hz
  have he : (∑' r : ℕ, starTerm starX starQ y (r+1)) = -1 := by linear_combination hz
  rw [he,norm_neg,norm_one] at htail
  norm_num at htail

private theorem starA_at_x_pos : 0 < (starA starX).re := by
  let x : ℝ := φ⁻¹
  let q : ℝ := -x^2
  have hx : starX = x := rfl
  have hq : starQ = q := by simp [starQ,hx,q]
  have hx₀ : 0 < x := inv_pos.mpr Real.goldenRatio_pos
  have hx₁ : x ≤ 1 := by
    have h := starX_le
    rw [hx,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx₀] at h
    linarith
  have hq₁ : |q| ≤ 1/2 := by simpa [hq,Real.norm_eq_abs] using starQ_le
  have hp (k l : ℕ) (hk : 1 ≤ k) : 0 < 1-q^k*x^l := by
    have h₁ : |q|^k ≤ 1/2 := (pow_le_pow_left₀ (abs_nonneg q) hq₁ k).trans
      (by simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) hk)
    have h₂ : x^l ≤ 1 := pow_le_one₀ hx₀.le hx₁
    have hh : |q^k*x^l| ≤ 1/2 := by
      rw [abs_mul,abs_pow,abs_of_nonneg (pow_nonneg hx₀.le l)]
      exact (mul_le_mul h₁ h₂ (pow_nonneg hx₀.le l) (by norm_num)).trans_eq (mul_one _)
    linarith [(abs_le.mp hh).2]
  have hstep (r : ℕ) : ∃ t : ℝ, starStep starX starQ starX r = t ∧ 0 ≤ t := by
    refine ⟨x*x*((1-q^(r+1)*x^12)*(1-q^(r+1)*x^14)) /
      ((1-q^(r+1))*(1-q^(r+2)*x^28)), ?_, ?_⟩
    · simp [starStep,hx,hq]
    · apply div_nonneg
      · exact mul_nonneg (mul_nonneg hx₀.le hx₀.le)
          (mul_nonneg (hp (r+1) 12 (by omega)).le (hp (r+1) 14 (by omega)).le)
      · refine mul_nonneg ?_ (hp (r+2) 28 (by omega)).le
        simpa only [pow_zero,mul_one] using (hp (r+1) 0 (by omega)).le
  have hterm (r : ℕ) : ∃ t : ℝ, starTerm starX starQ starX r = t ∧ 0 ≤ t := by
    induction r with
    | zero => exact ⟨1, by simp [starTerm], by norm_num⟩
    | succ r ih =>
      obtain ⟨u, hu, hu₀⟩ := hstep r
      obtain ⟨v, hv, hv₀⟩ := ih
      exact ⟨u*v, by rw [starTerm,hu,hv,Complex.ofReal_mul], mul_nonneg hu₀ hv₀⟩
  have hs : Summable (starTerm starX starQ starX) := by
    apply Summable.of_norm_bounded (g := fun r => 1024*(9/10 : ℝ)^r)
    · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num : (9/10:ℝ) < 1)).mul_left 1024
    · exact star_term_geom starX_le starQ_le (starX_le.trans (by norm_num))
  have hr := Complex.hasSum_re hs.hasSum
  have hge : 1 ≤ (starA starX).re := by
    change 1 ≤ (∑' r, starTerm starX starQ starX r).re
    rw [← hr.tsum_eq]
    have hle := hr.summable.le_tsum 0 (fun r _ => by
      obtain ⟨v,hv,hv'⟩ := hterm r
      simpa [hv] using hv')
    simpa [starTerm] using hle
  linarith

theorem starA_orbit_ne (j : ℕ) : starA (starOrbit j) ≠ 0 := by
  cases j with
  | zero =>
    simp only [starOrbit,pow_zero,mul_one]
    intro hz
    have h := starA_at_x_pos
    rw [hz,Complex.zero_re] at h
    exact lt_irrefl _ h
  | succ j =>
    apply starA_ne_small
    have hq : ‖starQ^(j+1)‖ ≤ 1/2 := by
      rw [norm_pow,pow_succ]
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) (starQ_le.trans (by norm_num)))
        (norm_nonneg _)).trans (by simpa using starQ_le)
    rw [starOrbit,norm_mul]
    exact (mul_le_mul starX_le hq (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)

theorem starSlope_at_x : starSlope starX = starX^8*(1+starQ^8)/(1-starQ^9) := by
  have hA : starSum starX starQ starX ≠ 0 := by simpa [starOrbit,starA] using starA_orbit_ne 0
  have hp : ‖starQ^9‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (starQ_le.trans_lt (by norm_num)) (by decide)
  have hden : 1-starQ^9 ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h,norm_one] at hp
    exact lt_irrefl _ hp
  have hr : starOtherSum starX starQ starX / starSum starX starQ starX = (1+starQ^8)/(1-starQ^9) := by
    apply (div_eq_div_iff hA hden).mpr
    simpa [mul_comm] using starAlign_at_x
  unfold starSlope starB starA
  calc
    _ = starX^8*(starOtherSum starX starQ starX / starSum starX starQ starX) := by rw [pow_succ']; ring
    _ = _ := by rw [hr]; ring

end FibFrame.Packed
