import AssemblyCuts

/-! Approximation data for blocks ending in at most one exceptional letter.
All errors are uniform in the radix, including the rounding of the log heights. -/
namespace PiClose

open Real PiExchange

noncomputable def denom (b n : ℕ) := (b-1) * b^n
noncomputable def numer (b n : ℕ) : ℤ := (⌊π*(b:ℝ)^(n+1)⌋₊:ℤ) - ⌊π*(b:ℝ)^n⌋₊
noncomputable def spanLog (n y : ℕ) : ℝ := log y - log n

variable {b n y : ℕ}

theorem denom_ge (hb : 2 ≤ b) (hn : 1 ≤ n) : 2 ≤ denom b n := by
  have hs : b ≤ b^n := Nat.le_self_pow (by omega) b
  exact hb.trans (hs.trans (Nat.le_mul_of_pos_left _ (by omega)))

theorem log_denom (hb : 2 ≤ b) (n : ℕ) :
    log (denom b n) = log ((b-1:ℕ) : ℝ) + n * log b := by
  have h : 0 < b - 1 := by omega
  have b' : 0 < b := by omega
  simp only [denom,Nat.cast_mul,Nat.cast_pow, log_mul (by positivity : ((b-1:ℕ):ℝ) ≠ 0)
    (by positivity : (b:ℝ)^n ≠ 0),log_pow]

theorem log_denom_le (hb : 2 ≤ b) (n : ℕ) :
    log (denom b n) ≤ (n+1 : ℝ)*log b := by
  rw [log_denom hb]
  have : 0 < b-1 := by omega
  have hlog := log_le_log (by positivity : (0:ℝ) < (b-1:ℕ))
    (show ((b-1:ℕ):ℝ) ≤ b by exact_mod_cast Nat.sub_le b 1)
  linarith

theorem log_b_half (hb : 2 ≤ b) : (1:ℝ)/2 ≤ log b := by
  have h : (2:ℝ) ≤ b := by exact_mod_cast hb
  linarith [Real.log_two_gt_d9, log_le_log (by norm_num : (0:ℝ) < 2) h]

theorem weight_denom_lower (hb : 2 ≤ b) (n : ℕ) :
    n * log b ≤ weight (denom b n) := by
  apply le_trans _ (Nat.le_ceil _)
  rw [log_denom hb]
  exact le_add_of_nonneg_left (log_natCast_nonneg _)

theorem span_exp (hn : 0 < n) (hy : n < y) :
    exp (spanLog n y) = (y:ℝ)/n := by
  have : 0 < y := by omega
  rw [spanLog,exp_sub,exp_log (by positivity),exp_log (by positivity)]

theorem length_slack (hn : 0 < n) (hy : n < y) (ν : ℝ)
    (hl : ν ≤ exp (spanLog n y - 5/(n:ℝ))) :
    ν * (n+1:ℝ) ≤ (n:ℝ) + (↑(y-n-2:ℕ):ℝ) := by
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hny : (n:ℝ) + 1 ≤ y := by exact_mod_cast hy
  rw [exp_sub, span_exp hn hy] at hl
  have e : ((n:ℝ)+5)/n ≤ exp (5/n) := by
    convert Real.add_one_le_exp (5/(n:ℝ)) using 1
    field_simp
    ring
  have hν : ν ≤ (y:ℝ)/(n+5) := by
    calc
      _ ≤ _ := hl
      _ ≤ ((y:ℝ)/n)/(((n:ℝ)+5)/n) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) e
      _ = _ := by field_simp
  have hu : (y:ℝ) ≤ n + (↑(y-n-2:ℕ):ℝ) + 2 := by
    exact_mod_cast (show y ≤ n + (y-n-2) + 2 by omega)
  apply (mul_le_mul_of_nonneg_right hν (by positivity : (0:ℝ) ≤ n+1)).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [show 0 ≤ (↑(y-n-2:ℕ):ℝ) by positivity,
    mul_le_mul_of_nonneg_right hu (by positivity : (0:ℝ) ≤ n+1)]

theorem block_error (hb : 2 ≤ b) (hn : 0 < n) (hy : n < y)
    (h : ∀ k, k < y - n - 2 → digit b (n+k) = digit b (n+1+k))
    (ν : ℝ) (hv : 1 ≤ ν) (hl : ν ≤ exp (spanLog n y - 5/(n:ℝ))) :
    |π - (numer b n:ℝ) / denom b n| < (denom b n:ℝ)^(-ν) := by
  let q := denom b n
  let p := numer b n
  have qp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from lt_of_lt_of_le (by decide) (denom_ge hb hn))
  have hb' : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have he : |(q:ℝ)*π-p| = |tailAt b n - tailAt b (n+1)| := by
    rw [abs_sub_comm (tailAt b n)]
    congr 1
    unfold q p denom numer tailAt
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ b)]
    push_cast
    ring
  have e := agreement b hb n (n+1) (y-n-2) h
  rw [← he] at e
  have bound : (q:ℝ)^(ν-1) ≤ (b:ℝ)^(y-n-2) := by
    rw [Real.rpow_def_of_pos qp, ← Real.exp_log (by positivity : (0:ℝ) < (b:ℝ)^(y-n-2)),
      Real.exp_le_exp, Real.log_pow]
    have x := mul_le_mul_of_nonneg_right (log_denom_le hb n) (sub_nonneg.mpr hv)
    have y' := mul_le_mul_of_nonneg_right (length_slack hn hy ν hl) (log_b_half hb |>.trans' (by norm_num : (0:ℝ) ≤ 1/2))
    change log (denom b n) * _ ≤ _
    linarith [log_b_half hb]
  have e' := lt_of_le_of_lt (mul_le_mul_of_nonneg_right bound (abs_nonneg _)) e
  change |π - (p:ℝ)/q| < (q:ℝ)^(-ν)
  rw [← mul_lt_mul_iff_right₀ (Real.rpow_pos_of_pos qp ν), ← Real.rpow_add qp, add_neg_cancel,
      Real.rpow_zero]
  convert e' using 1
  have em : |(q:ℝ)*π-p| = (q:ℝ) * |π - (p:ℝ)/q| := by
    rw [show (q:ℝ)*π-p = (q:ℝ) * (π - (p:ℝ)/q) by field_simp,
        abs_mul, abs_of_pos qp]
  rw [Real.rpow_sub qp, Real.rpow_one, em]
  field_simp

theorem weight_error (hb : 2 ≤ b) (hn : 0 < n) :
    log n + log (log b) ≤ log (weight (denom b n)) ∧
    log (weight (denom b n)) ≤ log n + log (log b) + 3 / (n:ℝ) := by
  have hb' : 0 < log b := by linarith [log_b_half hb]
  have hp : 0 < (n:ℝ) * log b := by positivity
  have hm := weight_denom_lower hb n
  have hq := hp.trans_le hm
  have hl : weight (denom b n) ≤ (n+3:ℝ) * log b := by
    have hg : weight (denom b n) < log (denom b n) + 1 := Nat.ceil_lt_add_one (log_natCast_nonneg _)
    linarith [log_denom_le hb n,log_b_half hb]
  rw [← log_mul (by positivity) (by positivity)]
  refine ⟨log_le_log hp hm, ?_⟩
  have e := log_le_sub_one_of_pos (div_pos hq hp)
  rw [log_div hq.ne' hp.ne'] at e
  have : weight (denom b n) / ((n:ℝ) * log b) ≤ 1 + 3 / (n:ℝ) := by
    rw [div_le_iff₀ hp]
    apply hl.trans
    field_simp
    linarith
  linarith

theorem block_span_le (ex : Exclusion) :
    ∃ A : ℝ, ∀ {b X N : ℕ} (B : Blocks b X N), 2 ≤ b → A ≤ X →
      ∀ i, spanLog (B.start i) (B.stop i) ≤ 2 := by
  obtain ⟨A,hA⟩ := cubic_height ex
  refine ⟨max 10 (2*A+1), ?_⟩
  intro b X N B hb hx i
  have h0 : (10:ℝ) ≤ B.start i :=
    (le_max_left _ _).trans (hx.trans (Nat.cast_le.mpr (B.lower i)))
  have h1 : 2*A+1 ≤ B.start i :=
    (le_max_right _ _).trans (hx.trans (Nat.cast_le.mpr (B.lower i)))
  have hn : 0 < B.start i := by exact_mod_cast (by linarith : (0:ℝ) < B.start i)
  have hq : A < weight (denom b (B.start i)) := by
    refine lt_of_lt_of_le ?_ (weight_denom_lower hb _)
    nlinarith [log_b_half hb]
  by_contra! he
  have hc : 3 ≤ exp (spanLog (B.start i) (B.stop i) - 5 / (B.start i:ℝ)) := by
    rw [← log_le_iff_le_exp (by norm_num : (0:ℝ) < 3)]
    have hn' : 5 / (B.start i:ℝ) ≤ 1/2 := by rw [div_le_iff₀ (by positivity)];linarith
    have hl := log_le_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) ≤ 2*2)
    rw [log_mul (by norm_num) (by norm_num)] at hl
    linarith [log_two_lt_d9]
  exact (hA _ _ (denom_ge hb hn) hq).not_ge (block_error hb hn (B.longer i)
    (B.constant i) 3 (by norm_num) hc).le

#print axioms block_span_le
end PiClose
