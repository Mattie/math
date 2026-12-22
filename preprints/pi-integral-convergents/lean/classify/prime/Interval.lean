module

public import classify.prime.Weight

@[expose] public section

/-! Elementary lower bound for the prime interval (x/65,x].
Use a signed combination of log-factorials to minorize the characteristic
function after expansion by von Mangoldt. The certificate's residual terms
are bounded by rescaled copies of the elementary upper estimate for ψ. -/

noncomputable section
namespace PiPrime
open Real Finset Chebyshev

lemma log_cost {x : ℝ} (hx : 4000000 ≤ x) : 1 + log x ≤ 0.0000043 * x := by
  have h := log_le_sub_one_of_pos (show 0 < x / 2^22 by linarith)
  rw [log_div (by linarith) (by positivity), log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith [Real.log_two_lt_d9]

lemma row_cost {x : ℝ} (hx : 4000000 ≤ x) {d : ℕ} (hd : 0 < d) (hd' : d ≤ 1100)
    (w : ℕ) :
    |(d:ℝ) * w * T (x/d) - (w * x * (log x - 1) - w * x * log d)| ≤
      d * (w:ℝ) * 0.0000043 * x := by
  have hx0 : 0 < x := by linarith
  have hd0 : (0:ℝ) < d := by positivity
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : (d:ℝ) ≤ 1100 := by exact_mod_cast hd'
  have hy : 1 ≤ x / d := (one_le_div hd0).mpr (by linarith)
  have hf := abs_le.mp (factorial_real _ hy)
  have hl := log_le_log (by positivity : 0 < x/d) (div_le_self hx0.le hd1)
  have e : (d:ℝ) * w * (F (x/d) - 1) = w * x * (log x - 1) - w * x * log d := by
    rw [F, log_div hx0.ne' hd0.ne']
    field_simp
    ring
  rw [← e, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ d * (w:ℝ)),
    mul_assoc ((d:ℝ) * w)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [abs_le]
  constructor <;> linarith [log_cost hx]

lemma compare_logs {a b m n : ℕ} (ha : 0 < a) (h : a^m ≤ b^n) :
    (m:ℝ)*log a ≤ n * log b := by
  have hl := log_le_log (show (0:ℝ) < (a:ℝ)^m by positivity)
    (show (a:ℝ)^m ≤ (b:ℝ)^n by exact_mod_cast h)
  rwa [log_pow, log_pow] at hl

lemma pos_W {x : ℝ} (hx : 4000000 ≤ x) (p : Rows)
    (hp : ∀ r ∈ p, 0 < r.1 ∧ r.1 ≤ 1100 ∧ r.1^16384 ≤ 2^r.2.2) :
    slope p * x * (log x - 1) - logNum p * x * log 2 / 16384 -
      height p * 0.0000043 * x ≤ W x (Frow p) := by
  induction p with
  | nil => simp [slope, logNum, height, W, Frow, dot]
  | cons r p ih =>
    obtain ⟨hd,hd',hh⟩ := hp r (by simp)
    have hlog := compare_logs hd hh
    clear hh
    norm_num only [Nat.cast_ofNat] at hlog
    have hm := mul_le_mul_of_nonneg_left hlog (show (0:ℝ) ≤ r.2.1 * x by
      have : 0 < x := by linarith
      positivity)
    rw [W_cons]
    have ih' := ih (fun a ha => hp a (by simp [ha]))
    simp only [slope, height, logNum, dot, Nat.cast_add, Nat.cast_mul] at ih' ⊢
    linarith [(abs_le.mp (row_cost hx hd hd' r.2.1)).1]

lemma neg_W {x : ℝ} (hx : 4000000 ≤ x) (p : Rows)
    (hp : ∀ r ∈ p, 0 < r.1 ∧ r.1 ≤ 1100 ∧ 2^r.2.2 ≤ r.1^16384) :
    W x (Frow p) ≤ slope p * x * (log x - 1) - logNum p * x * log 2 / 16384 +
      height p * 0.0000043 * x := by
  induction p with
  | nil => simp [slope, logNum, height, W, Frow, dot]
  | cons r p ih =>
    obtain ⟨hd,hd',hh⟩ := hp r (by simp)
    have hlog := compare_logs (by decide : 0 < (2:ℕ)) hh
    clear hh
    norm_num only [Nat.cast_ofNat] at hlog
    have hm := mul_le_mul_of_nonneg_left hlog (show (0:ℝ) ≤ r.2.1 * x by
      have : 0 < x := by linarith
      positivity)
    rw [W_cons]
    have ih' := ih (fun a ha => hp a (by simp [ha]))
    simp only [slope, height, logNum, dot, Nat.cast_add, Nat.cast_mul] at ih' ⊢
    linarith [(abs_le.mp (row_cost hx hd hd' r.2.1)).2]

set_option exponentiation.threshold 16384 in
theorem psi_interval {x : ℝ} (hx : 4000000 ≤ x) :
    0.9692 * x ≤ ψ x - ψ (x/65) := by
  have hx0 : 0 ≤ x := by linarith
  have hp := pos_W hx pRows p_ok
  have hn := neg_W hx nRows n_ok
  have hw := W_interval hx0
  rw [slope_ok] at hp
  rw [← log_ok, Nat.cast_add] at hn
  have hsum : (height pRows:ℝ) + height nRows = 1973652133142 := by exact_mod_cast heights
  have hlog := mul_le_mul_of_nonneg_right log_two_gt_d9.le hx0
  unfold scale at hw
  norm_num only [Nat.cast_ofNat] at hw hn
  linarith [congrArg (fun t : ℝ => t*x) hsum]

theorem theta_interval {x : ℝ} (hx : 4000000 ≤ x) :
    0.967 * x ≤ θ x - θ (x/65) := by
  linarith [psi_interval hx, higher hx, theta_le_psi (x/65)]
