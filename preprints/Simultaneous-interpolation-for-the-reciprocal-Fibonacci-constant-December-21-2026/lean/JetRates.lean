module

public import JetSlopeGrowth

@[expose] public section

open scoped PowerSeries

namespace Thin

theorem jet_scale_ratio (q : ℝ) (hq : |q| ≠ 1) :
    ∃ U : ℝ, 0 < U ∧ ∀ n (i : Fin n), |q|^(i : ℕ) / |1-q^n| ≤ U := by
  let r := |q|
  have hr : 0 ≤ r := abs_nonneg q
  obtain hr1 | hr1 := lt_or_gt_of_ne hq
  · change r < 1 at hr1
    have hd : 0 < 1-r := by linarith
    refine ⟨(1-r)⁻¹, inv_pos.mpr hd, fun n i => ?_⟩
    have hRn : r^n ≤ r := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) i.isLt))
      rw [pow_succ]
      exact mul_le_of_le_one_left hr (pow_le_one₀ hr hr1.le)
    have hdiff : 1-r ≤ |1-q^n| := by
      have h := abs_add_le (1-q^n) (q^n)
      rw [sub_add_cancel, abs_one, abs_pow] at h
      change 1 ≤ |1-q^n| + r^n at h
      linarith
    apply (div_le_iff₀ (hd.trans_le hdiff)).mpr
    calc
      _ ≤ 1 := pow_le_one₀ hr hr1.le
      _ = (1-r)⁻¹*(1-r) := (inv_mul_cancel₀ hd.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hd.le)
  · change 1 < r at hr1
    have hr0 : 0 < r := by linarith
    have hd : 0 < 1-r⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hr1)
    refine ⟨(1-r⁻¹)⁻¹, inv_pos.mpr hd, fun n i => ?_⟩
    have h1 : r ≤ r^n := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) i.isLt))
      rw [pow_succ]
      exact le_mul_of_one_le_left hr (one_le_pow₀ hr1.le)
    have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hr)
    rw [mul_inv_cancel₀ hr0.ne'] at h2
    have hdiff : r^n*(1-r⁻¹) ≤ |1-q^n| := by
      have h := abs_add_le (q^n-1) (1 : ℝ)
      rw [sub_add_cancel, abs_one, abs_pow, abs_sub_comm] at h
      change r^n ≤ |1-q^n| + 1 at h
      linarith only [h, h2]
    apply (div_le_iff₀ ((mul_pos (pow_pos hr0 _) hd).trans_le hdiff)).mpr
    calc
      _ ≤ r^n := pow_le_pow_right₀ hr1.le i.isLt.le
      _ = (1-r⁻¹)⁻¹ * (r^n*(1-r⁻¹)) := by
        rw [mul_comm (r^n), ← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hd.le)

theorem jet_pow_ne_one (q : ℝ) (hq : |q| ≠ 1) (n : ℕ) (hn : 0 < n) :
    q^n ≠ 1 := by
  intro h
  have hh : |q|^n = 1 := by rw [← abs_pow, h, abs_one]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain hs | hs := lt_or_gt_of_ne hq
  · have hp := pow_le_one₀ (abs_nonneg q) hs.le (n := m)
    rw [pow_succ] at hh
    have := mul_le_of_le_one_left (abs_nonneg q) hp
    linarith
  · have hp := one_le_pow₀ hs.le (n := m)
    rw [pow_succ] at hh
    have := le_mul_of_one_le_left (abs_nonneg q) hp
    linarith

/-- Transfer of an exponential coordinate bound to any compatible
quadratic weight, with base inflation absorbing the geometric sums. -/
theorem jetSlope_exists_weighted_bound (q : ℝ) (a b c : ℝ⟦X⟧) (D : ℕ) (W : ℕ → ℝ)
    (hq : |q| ≠ 1)
    (hW : ∀ n, 0 ≤ W n) (hW₀ : W 0 = 1)
    (hWmul : ∀ i j, W i * W j ≤ W (i+j))
    (hmono : Monotone W)
    (hscale : ∀ n (i : Fin n), D ≤ n-(i : ℕ) → |q|^(i : ℕ) * W i ≤ W n)
    (hb₀ : ∀ k < D, PowerSeries.coeff k b = 0)
    (hABC : ∃ M : ℝ, 0 < M ∧ ∀ k > 0, |PowerSeries.coeff k a| ≤ M^k ∧
      |PowerSeries.coeff k b| ≤ M^k ∧ |PowerSeries.coeff k c| ≤ M^k) :
    ∃ R > 0, ∀ n, |PowerSeries.coeff n (jetSlope q a b c)| ≤ R^n * W n := by
  obtain ⟨M, hM, hABC⟩ := hABC
  obtain ⟨U, hU, hsmall⟩ := jet_scale_ratio q hq
  let L := max 1 U
  have hL : 1 ≤ L := le_max_left _ _
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let S := 4*M*L
  have hS : 0 < S := by dsimp [S]; positivity
  have hS4 : S/4 = M*L := by dsimp [S]; ring
  have hpow (k : ℕ) : M^k ≤ (S/4)^k := by
    rw [hS4]
    exact pow_le_pow_left₀ hM.le (le_mul_of_one_le_right hM.le hL) _
  have hA (k : ℕ) (hk : 0 < k) : |PowerSeries.coeff k a| ≤ (S/4)^k :=
    (hABC k hk).1.trans (hpow k)
  have hB (k : ℕ) (hk : 0 < k) : |PowerSeries.coeff k b| ≤ (S/4)^k :=
    (hABC k hk).2.1.trans (hpow k)
  have hC (k : ℕ) (hk : 0 < k) : |PowerSeries.coeff k c| *U ≤ (S/4)^k := by
    rw [hS4, mul_pow]
    have hLk : U ≤ L^k := by
      have hl : L ≤ L^k := by
        have := pow_le_pow_right₀ hL (Nat.succ_le_of_lt hk)
        simpa only [pow_one] using this
      exact (le_max_right 1 U).trans hl
    exact mul_le_mul (hABC k hk).2.2 hLk hU.le (pow_nonneg hM.le _)
  have hLift := jetLift_weight q a b c S U D W hS hU.le hW hW₀ hmono hsmall hscale hA hB hb₀ hC
  exact ⟨4*S, by positivity, jetSlope_weight q a b c S W hS hW hWmul hLift⟩

theorem jetSlope_geometric_bound (q : ℝ) (a b c : ℝ⟦X⟧) (D : ℕ)
    (hq : |q| < 1) (hb₀ : ∀ k < D, PowerSeries.coeff k b = 0)
    (hABC : ∃ M : ℝ, 0 < M ∧ ∀ k > 0, |PowerSeries.coeff k a| ≤ M^k ∧
      |PowerSeries.coeff k b| ≤ M^k ∧ |PowerSeries.coeff k c| ≤ M^k) :
    ∃ R > 0, ∀ n, |PowerSeries.coeff n (jetSlope q a b c)| ≤ R^n := by
  have h := jetSlope_exists_weighted_bound q a b c D (fun _ => 1) hq.ne
    (fun _ => zero_le_one) rfl (fun _ _ => by simp) (fun _ _ _ => le_rfl)
    (fun _ i _ => by simpa only [mul_one] using pow_le_one₀ (abs_nonneg q) hq.le (n := (i : ℕ)))
    hb₀ hABC
  simpa only [mul_one] using h

noncomputable def jetQuadraticWeight (φ : ℝ) (D : ℕ) (n : ℕ) : ℝ :=
  φ^((n : ℝ)^2/(D : ℝ))

theorem jetSlope_quadratic_bound (φ q : ℝ) (a b c : ℝ⟦X⟧) (D : ℕ)
    (hφ : 1 < φ) (hD : 0 < D) (hq : |q| = φ^2)
    (hb₀ : ∀ k < D, PowerSeries.coeff k b = 0)
    (hABC : ∃ M : ℝ, 0 < M ∧ ∀ k > 0, |PowerSeries.coeff k a| ≤ M^k ∧
      |PowerSeries.coeff k b| ≤ M^k ∧ |PowerSeries.coeff k c| ≤ M^k) :
    ∃ R > 0, ∀ n, |PowerSeries.coeff n (jetSlope q a b c)| ≤ R^n * jetQuadraticWeight φ D n := by
  have hφ0 : 0 < φ := by linarith
  have hDr : 0 < (D : ℝ) := by exact_mod_cast hD
  have hq1 : 1 < |q| := by
    rw [hq]
    nlinarith
  refine jetSlope_exists_weighted_bound q a b c D (jetQuadraticWeight φ D) hq1.ne'
    (fun _ => Real.rpow_nonneg hφ0.le _) (by simp [jetQuadraticWeight]) ?_ ?_ ?_ hb₀ hABC
  · intro i j
    simp only [jetQuadraticWeight, Nat.cast_add, ← Real.rpow_add hφ0]
    apply Real.rpow_le_rpow_of_exponent_le hφ.le
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hDr.le
    nlinarith only [mul_nonneg (Nat.cast_nonneg i : 0 ≤ (i : ℝ)) (Nat.cast_nonneg j : 0 ≤ (j : ℝ))]
  · intro i j hij
    simp only [jetQuadraticWeight]
    apply Real.rpow_le_rpow_of_exponent_le hφ.le
    apply div_le_div_of_nonneg_right _ hDr.le
    have h : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    exact pow_le_pow_left₀ (Nat.cast_nonneg i) h _
  · intro n i hi
    have hqpow : |q|^(i : ℕ) = φ^(2*((i : ℕ) : ℝ)) := by
      rw [hq, ← pow_mul, ← Real.rpow_natCast]
      push_cast
      rfl
    rw [hqpow]
    simp only [jetQuadraticWeight, ← Real.rpow_add hφ0]
    apply Real.rpow_le_rpow_of_exponent_le hφ.le
    have hi' : (D : ℝ) ≤ (n : ℝ) - ((i : ℕ) : ℝ) := by
      rw [← Nat.cast_sub i.isLt.le]
      exact_mod_cast hi
    have hni : ((i : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast i.isLt.le
    have hii : 0 ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    have hprod := mul_le_mul hi' (show 2*((i : ℕ) : ℝ) ≤ (n : ℝ)+((i : ℕ) : ℝ) by linarith)
      (by positivity) (sub_nonneg.mpr hni)
    apply (le_div_iff₀ hDr).mpr
    have he : (((i : ℕ) : ℝ)^2/(D : ℝ))*(D : ℝ) = ((i : ℕ) : ℝ)^2 :=
      div_mul_cancel₀ _ hDr.ne'
    rw [add_mul, he]
    nlinarith only [hprod]

end Thin
