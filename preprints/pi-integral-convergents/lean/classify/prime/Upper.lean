module

public import classify.prime.Factorial
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

noncomputable section
namespace PiPrime
open Real Finset Chebyshev
open ArithmeticFunction hiding log

lemma T_nat (n : ℕ) : T n = log n.factorial := by
  induction n with
  | zero => simp [T]
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity)
      (by exact_mod_cast (Nat.factorial_pos n).ne'), ← ih]
    simp only [T, Nat.floor_natCast]
    rw [show Ioc 0 (n + 1) = insert (n+1) (Ioc 0 n) by
        ext k; simp only [mem_insert, mem_Ioc]; omega, sum_insert (by simp)]

lemma T_at (n m : ℕ) (hm : m ≤ n) :
    T m = ∑ k ∈ Ioc 0 n, Λ k * (↑(m/k) : ℝ) := by
  rw [T_expansion, Nat.floor_natCast]
  apply sum_subset (Ioc_subset_Ioc_right hm)
  intro k hk hk'
  have : m < k := by simp only [mem_Ioc] at hk hk'; omega
  simp [Nat.div_eq_of_lt this]

lemma psi_at (n m : ℕ) (hm : m ≤ n) :
    ψ m = ∑ k ∈ Ioc 0 n, Λ k * (if k ≤ m then 1 else 0) := by
  have he : Ioc 0 m = (Ioc 0 n).filter (fun k => k ≤ m) := by
    ext k
    simp only [mem_Ioc, mem_filter]; omega
  rw [psi, Nat.floor_natCast, he, sum_filter]
  simp [mul_ite]

lemma upper_nat (n : ℕ) : ψ n ≤ 2 * log 2 * n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n ≤ 1
    · rw [psi_eq_zero_of_le_one (by exact_mod_cast h)]
      positivity
    let a := n/2
    let b := n-a
    have ha : a ≤ n := by unfold a; omega
    have hb : b < n := by unfold b a; omega
    have hab : a ≤ b := by unfold b a; omega
    have hsum : a + b = n := by unfold b; omega
    have hT : ψ n + T a + T b ≤ ψ b + T n := by
      rw [T_at n a ha, T_at n b hb.le, T_at n n le_rfl,
        psi_at n b hb.le, psi_at n n le_rfl, ← sum_add_distrib,
        ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun k hk => ?_
      have hk0 := (mem_Ioc.mp hk).1
      have hkn := (mem_Ioc.mp hk).2
      rw [ite_eq_left hkn, ← mul_add, ← mul_add, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ vonMangoldt_nonneg
      by_cases hkb : k ≤ b
      · rw [ite_eq_left hkb, add_assoc]
        gcongr
        exact_mod_cast (show a/k + b/k ≤ n/k by rw [← hsum]; exact Nat.div_add_div_le_add_div)
      · rw [ite_eq_right hkb, Nat.div_eq_of_lt (show a < k by omega),
          Nat.div_eq_of_lt (show b < k by omega)]
        have : 1 ≤ n/k := Nat.div_pos hkn hk0
        simpa using (show (1:ℝ) ≤ (n/k:ℕ) by exact_mod_cast this)
    have hc : T n = log (n.choose a) + T a + T b := by
      rw [T_nat, T_nat, T_nat, ← log_mul (by exact_mod_cast (Nat.choose_pos ha).ne')
        (by exact_mod_cast (Nat.factorial_pos a).ne'), ← log_mul
        (by exact_mod_cast (Nat.mul_pos (Nat.choose_pos ha) (Nat.factorial_pos a)).ne')
        (by exact_mod_cast (Nat.factorial_pos b).ne'), ← Nat.cast_mul, ← Nat.cast_mul]
      rw [Nat.choose_mul_factorial_mul_factorial ha]
    have hchoose : n.choose a ≤ 2^(2*a) := by
      have he : n-1+1=n := by omega
      have hh := Nat.choose_succ_le_two_pow (n-1) a
      rw [he] at hh
      exact hh.trans (Nat.pow_le_pow_right (by decide) (by unfold a; omega))
    have hlog := log_le_log (show (0:ℝ) < n.choose a by exact_mod_cast Nat.choose_pos ha)
      (show (n.choose a:ℝ) ≤ (2:ℝ)^(2*a) by exact_mod_cast hchoose)
    rw [log_pow, Nat.cast_mul, Nat.cast_ofNat] at hlog
    have hn : (a:ℝ) + b = n := by exact_mod_cast hsum
    linarith [ih b hb, congrArg (fun t : ℝ => t * log 2) hn]

lemma upper {x : ℝ} (hx : 0 ≤ x) : ψ x ≤ 1.39*x := by
  rw [show ψ x = ψ ↑⌊x⌋₊ by simp [psi]]
  have h := Nat.floor_le hx
  linarith [upper_nat ⌊x⌋₊, mul_le_mul_of_nonneg_right log_two_lt_d9.le
    (Nat.cast_nonneg ⌊x⌋₊ : (0:ℝ) ≤ _)]

lemma higher {x : ℝ} (hx : 4000000 ≤ x) : ψ x - θ x ≤ 0.0021*x := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hsmall (k : ℝ) (hk : 2 ≤ k) : ψ (x ^ k⁻¹) ≤ 1.39 * √x := by
    apply (upper (rpow_nonneg hx0 _)).trans
    rw [Real.sqrt_eq_rpow]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply rpow_le_rpow_of_exponent_le hx1
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) hk
  have hs : 2000 ≤ √x := (le_sqrt (by norm_num) hx0).mpr (by linarith)
  nlinarith [psi_sub_theta_le_psi_add_psi_add_psi x,
    hsmall 2 le_rfl, hsmall 3 (by norm_num), hsmall 5 (by norm_num), sq_sqrt hx0]
