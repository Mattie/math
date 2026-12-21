module

public import Density

@[expose] public section

noncomputable section
namespace FibonacciPrimary
open Finset Filter Topology MeasureScout.Density

theorem dyadic_asymp {A T : ℕ → ℝ} {c : ℝ} (hA : ∀ n, A n = T (n/2) + A (n/2))
    (hB : ∀ n, 0 ≤ A n ∧ A n ≤ (n:ℝ)^2)
    (hT0 : T 0 = 0) (hT : asymp T c) : asymp A (c/3) := by
  have hu (k n : ℕ) :
      A n = (∑ j ∈ range k, T (n/(2^(j+1)))) + A (n/(2^k)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      rw [ih, hA (n/2^k), Nat.div_div_eq_div_mul, ← pow_succ]
      ring
  have hlim (k : ℕ) : Tendsto (fun n : ℕ => (∑ j ∈ range k, T (n/(2^(j+1))))/(n:ℝ)^2)
      atTop (𝓝 ((c/3)*(1-(1/4:ℝ)^k))) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hd : (0:ℕ) < 2^(k+1) := by positivity
      have h := ih.add (asymp_div hT0 hT hd)
      simp only [Nat.cast_pow, Nat.cast_ofNat] at h
      have he : (c/3)*(1-(1/4:ℝ)^k) + c*(1/((2:ℝ)^(k+1))^2) =
          (c/3)*(1-(1/4:ℝ)^(k+1)) := by
        rw [← pow_mul, Nat.mul_comm (k+1) 2, pow_mul, show (2:ℝ)^2=4 by norm_num,
          ← one_div_pow, pow_succ]
        ring
      rw [he] at h
      exact h.congr' (Eventually.of_forall fun n => by
        dsimp only
        rw [sum_range_succ, add_div])
  have hceil (k : ℕ) :
      ∀ᶠ n : ℕ in atTop, 0 ≤ A (n/(2^k))/(n:ℝ)^2 ∧
        A (n/(2^k))/(n:ℝ)^2 ≤ (1/4:ℝ)^k := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hk' : (0:ℝ) < (2:ℝ)^k := by positivity
    have hb : ((n/2^k:ℕ):ℝ) ≤ (n:ℝ)/(2:ℝ)^k := by
      apply (le_div_iff₀ hk').mpr
      exact_mod_cast Nat.div_mul_le_self n (2^k)
    refine ⟨div_nonneg (hB _).1 (sq_nonneg _), ?_⟩
    calc
      _ ≤ ((n:ℝ)/(2:ℝ)^k)^2/(n:ℝ)^2 := by
        exact div_le_div_of_nonneg_right ((hB _).2.trans
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2)) (sq_nonneg _)
      _ = _ := by
        rw [div_pow, div_right_comm, div_self (pow_ne_zero _ hn'.ne'),
          ← pow_mul, Nat.mul_comm k 2, pow_mul,
          show (2:ℝ)^2 = 4 by norm_num, ← one_div_pow]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hgeo := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num : (1/4:ℝ) < 1)
  have hm : Tendsto (fun k : ℕ => (|c/3|+1)*(1/4:ℝ)^k) atTop (𝓝 0) := by
    simpa using hgeo.const_mul (|c/3|+1)
  obtain ⟨k,hk⟩ := (hm.eventually (gt_mem_nhds (show 0 < ε/2 by positivity))).exists
  change (|c/3|+1)*(1/4:ℝ)^k < ε/2 at hk
  filter_upwards [Metric.tendsto_nhds.mp (hlim k) (ε/2) (by positivity), hceil k]
    with n hn hbound
  rw [Real.dist_eq] at hn ⊢
  unfold ratio
  rw [hu k n, add_div]
  let S := (∑ j ∈ range k, T (n/2^(j+1)))/(n:ℝ)^2
  let R := A (n/2^k)/(n:ℝ)^2
  let m := (1/4:ℝ)^k
  have he : S+R-c/3 = (S-(c/3)*(1-m)) + (R-(c/3)*m) := by ring
  change |S+R-c/3| < ε
  rw [he]
  refine (abs_add_le _ _).trans_lt ?_
  have hR : |R-c/3*m| ≤ (|c/3|+1)*m := by
    have hh := abs_sub R ((c/3)*m)
    rw [abs_of_nonneg hbound.1, abs_mul, abs_of_nonneg (show 0 ≤ m by positivity)] at hh
    calc
      _ ≤ R+|c/3| * m := hh
      _ ≤ _ := by dsimp [m,R] at *; nlinarith [hbound.2]
  change |S-c/3*(1-m)| < ε/2 at hn
  exact (add_lt_add_of_lt_of_le hn hR).trans (by dsimp [m] at *; linarith)

end FibonacciPrimary
