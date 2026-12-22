module

public import classify.wallis.Arithmetic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section
namespace PiWallis

open Real MeasureTheory
open scoped Nat

-- From the local Backhouse integral estimates.
theorem beta_unit (A B : ℕ) :
    (∫ x : ℝ in 0..1, x^A * (1-x)^B) =
      1 / (((A+B : ℕ) : ℝ) + 1) / ((A+B).choose B : ℝ) := by
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (A : ℂ)+1)
    (t := (B : ℂ)+1) (by simp; positivity) (by simp; positivity)
  rw [Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    show (A : ℂ) + 1 + (B + 1) = ((A+B+1 : ℕ) : ℂ) + 1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial, Nat.factorial_succ,
    ← Nat.add_choose_mul_factorial_mul_factorial A B] at h
  have h₁ : (↑(∫ x : ℝ in 0..1, x^A * (1-x)^B) : ℂ) =
      Complex.betaIntegral (A+1) (B+1) := by
    rw [← intervalIntegral.integral_ofReal, Complex.betaIntegral]
    simp only [add_sub_cancel_right, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.cpow_natCast]
  apply Complex.ofReal_injective
  rw [h₁]
  push_cast at h ⊢
  have hc : (↑((A+B).choose B) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : B ≤ A+B)).ne'
  have ha : (↑(A !) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos A).ne'
  have hb : (↑(B !) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos B).ne'
  have hp : (A : ℂ) + B + 1 ≠ 0 := by
    exact_mod_cast (by omega : A+B+1 ≠ 0)
  field_simp
  apply mul_left_cancel₀ (mul_ne_zero ha hb)
  linear_combination -h

def J (a b : ℕ) : ℝ :=
  ∫ x : ℝ in 0..1, x^a * (1-x)^b / √(1-x^2)

def S (a b : ℕ) (x : ℝ) := sin x ^ a * (1-sin x)^b

theorem J_eq (a b : ℕ) (hb : 0 < b) : J a b = ∫ x in 0..π/2, S a b x := by
  obtain _|b := b
  · omega
  let f (x : ℝ) := x^a * (1-x)^b * √(1-x^2) / (1+x)
  have he (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      x^a * (1-x)^(b+1) / √(1-x^2) = f x := by
    obtain ⟨hl,hr⟩ := hx
    rcases hr.eq_or_lt with h|h
    · simp [h,f]
    have hx' : 0 < 1-x^2 := by nlinarith
    unfold f
    rw [pow_succ]
    field_simp
    rw [sq_sqrt hx'.le]
    ring
  have hcont : ContinuousOn f (Set.Icc (0:ℝ) 1) := by
    unfold f
    have h₁ : Continuous (fun x : ℝ => x^a * (1-x)^b * √(1-x^2)) := by fun_prop
    have h₂ : Continuous (fun x : ℝ => 1+x) := by fun_prop
    exact h₁.continuousOn.div h₂.continuousOn
      (fun x hx => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one hx.1))
  have ht : sin '' Set.uIcc 0 (π/2) ⊆ Set.Icc (0:ℝ) 1 := by
    rintro _ ⟨x,hx,rfl⟩
    rw [Set.uIcc_of_le (by positivity)] at hx
    exact ⟨sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2,pi_pos]), sin_le_one _⟩
  have hu := intervalIntegral.integral_comp_mul_deriv' (a:=0) (b:=π/2)
    (fun x _ => hasDerivAt_sin x) continuous_cos.continuousOn (hcont.mono ht)
  rw [sin_zero, sin_pi_div_two] at hu
  refine Eq.trans (b := ∫ x in (0:ℝ)..1, f x) ?_ ?_
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact he _ hx
  rw [← hu]
  apply intervalIntegral.integral_congr
  intro x hx
  simp only [Function.comp_apply,S]
  rw [← he _ (ht ⟨x,hx,rfl⟩)]
  rw [Set.uIcc_of_le (by positivity)] at hx
  rw [← cos_eq_sqrt_one_sub_sin_sq (by linarith [hx.1,pi_pos]) hx.2]
  rcases hx.2.eq_or_lt with h|h
  · simp [h]
  exact div_mul_cancel₀ _ (cos_pos_of_mem_Ioo ⟨by linarith [hx.1,pi_pos],h⟩).ne'

theorem beta_le (a b : ℕ) (hb : 0 < b) :
    1 / (((a+b : ℕ) : ℝ) + 1) / ((a+b).choose b : ℝ) ≤ J a b := by
  have hc : Continuous (fun x : ℝ => x^a * (1-x)^b) := by fun_prop
  have hu := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=π/2)
    (fun x _ => hasDerivAt_sin x) continuous_cos.continuousOn hc
  rw [sin_zero,sin_pi_div_two] at hu
  rw [← beta_unit, ← hu, J_eq a b hb]
  change (∫ x in 0..π/2, S a b x * cos x) ≤ _
  have hs : Continuous (S a b) := by unfold S; fun_prop
  apply intervalIntegral.integral_mono_on (by positivity)
    ((hs.mul continuous_cos).intervalIntegrable _ _) (hs.intervalIntegrable _ _)
  intro x hx
  have h : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2,pi_pos])
  have h' : 0 ≤ 1 - sin x := sub_nonneg.mpr (sin_le_one _)
  exact mul_le_of_le_one_right (mul_nonneg (pow_nonneg h _) (pow_nonneg h' _)) (cos_le_one x)

end PiWallis

noncomputable section
open Finset Real
namespace PiWallis

theorem moment (j : ℕ) : (∫ x in 0..π/2, sin x ^ j) =
    (m j : ℝ) * (if j%2 = 0 then π/2 else 1) := by
  induction j using m.induct with
  | case1 => simp [m]
  | case2 => simp [m, integral_sin]
  | case3 j ih =>
    rw [integral_sin_pow, ih, m]
    simp only [sin_zero, sin_pi_div_two, cos_pi_div_two, zero_pow (Nat.succ_ne_zero j),
      zero_mul, mul_zero, sub_zero, zero_div, zero_add, show (j+2)%2 = j%2 by omega]
    push_cast
    ring

theorem expansion (a b : ℕ) (hb : 0 < b) :
    (-1 : ℝ)^a * J a b = (W a b 0 : ℝ)*(π/2) - (W a b 1 : ℝ) := by
  let f (k : ℕ) (x : ℝ) := ((-1 : ℝ)^(a+k) * b.choose k) * sin x ^ (a+k)
  have hf (x : ℝ) : (-1 : ℝ)^a * S a b x = ∑ k ∈ range (b+1), f k x := by
    unfold S
    rw [show (1:ℝ)-sin x = (-1)*sin x + 1 by ring, add_pow, Finset.mul_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    unfold f
    rw [pow_add,pow_add,mul_pow]
    ring
  rw [J_eq a b hb, ← intervalIntegral.integral_const_mul]
  simp_rw [hf]
  rw [intervalIntegral.integral_finsetSum (f:=f)
    (fun k _ => (show Continuous (f k) by unfold f; fun_prop).intervalIntegrable _ _)]
  unfold W
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  unfold f
  rw [intervalIntegral.integral_const_mul, moment]
  by_cases h : (a+k)%2 = 0
  · rw [Even.neg_one_pow (Nat.even_iff.mpr h)]
    simp [h]
    ring
  · have ho : (a+k)%2 = 1 := by omega
    rw [Odd.neg_one_pow (Nat.odd_iff.mpr ho)]
    simp [ho]

theorem error (a b : ℕ) (hb : 0 < b) :
    2 / ((a+b : ℕ) + 1 : ℝ) / ((a+b).choose b : ℝ) ≤
    |π - (r a b : ℝ)| * (W a b 0 : ℝ) := by
  have he : 0 < (W a b 0 : ℝ) := by exact_mod_cast W_pos a b 0 hb (by decide)
  have h := expansion a b hb
  have h' : (π - (r a b : ℝ)) * (W a b 0 : ℝ) = 2 * ((-1 : ℝ)^a * J a b) := by
    rw [h]
    unfold r
    push_cast
    field_simp
  rw [← abs_of_pos he, ← abs_mul, h', abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have ht := (beta_le a b hb).trans (le_abs_self (J a b))
  convert mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2) using 1
  ring

end PiWallis

open Finset
namespace PiWallis

def fc (n k : ℕ) := n.factorial / (k.factorial * (n-k).factorial)

def FW (a b i : ℕ) : ℚ :=
  ∑ k ∈ range (b+1), if (a+k)%2 = i then (fc b k : ℚ) * m (a+k) else 0

theorem fw_eq (a b i : ℕ) : FW a b i = W a b i := by
  apply sum_congr rfl
  intro k hk
  rw [Nat.choose_eq_factorial_div_factorial (Nat.le_of_lt_succ (mem_range.mp hk))]
  rfl

def test (a b : ℕ) : Bool :=
  let n := a+b
  decide (2^b * fc n b * (n+1)^9 < 4 * (2^(n+a))^2) ||
  decide ((((n+1) * fc n b : ℕ) : ℚ) * FW a b 0 <
    2 * (((2 * FW a b 1 / FW a b 0).den : ℚ))^2)

def row (n : ℕ) := (List.range (n-1)).all fun i => test (i+1) (n-(i+1))

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

theorem finite_table : (List.range 97).all (fun i => row (i+3)) = true := by
  decide +kernel

theorem finite (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (h : 3 ≤ a+b) (hh : a+b < 100) :
    2^b * (a+b).choose b * (a+b+1) < 4 * (q a b)^2 ∨
    ((((a+b+1) * (a+b).choose b : ℕ) : ℚ) * W a b 0 < 2 * (q a b : ℚ)^2) := by
  have ht := List.all_eq_true.mp finite_table (a+b-3) (List.mem_range.mpr (by omega))
  rw [show a+b-3+3 = a+b by omega] at ht
  have hu := List.all_eq_true.mp ht (a-1) (List.mem_range.mpr (by omega))
  rw [show a-1+1 = a by omega, show a+b-a = b by omega] at hu
  have hc : fc (a+b) b = (a+b).choose b :=
    (Nat.choose_eq_factorial_div_factorial (by omega)).symm
  simp only [test, Bool.or_eq_true, decide_eq_true_eq, hc, fw_eq] at hu
  rcases hu with hu|hu
  · left
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (a+b+1)^8)
    calc
      _ = 2^b * (a+b).choose b * (a+b+1)^9 := by ring
      _ < _ := hu
      _ ≤ 4 * ((a+b+1)^4 * q a b)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (q_lower _ _ hb) _)
      _ = _ := by ring
  · exact Or.inr hu

end PiWallis

noncomputable section
open Real
namespace PiWallis

def P (a b : ℕ) := (q a b : ℝ)^2 * |π - (r a b : ℝ)|

theorem P_bound (a b : ℕ) (hb : 0 < b) :
    2 * (q a b : ℝ)^2 ≤ P a b * (((a+b+1)*(a+b).choose b : ℕ) : ℝ) * (W a b 0 : ℝ) := by
  have hc : (0:ℝ) < (a+b).choose b := by exact_mod_cast Nat.choose_pos (by omega : b ≤ a+b)
  have h := error a b hb
  rw [div_le_iff₀ hc, div_le_iff₀ (by positivity)] at h
  unfold P
  rw [Nat.cast_mul, Nat.cast_add _ 1, Nat.cast_one]
  convert mul_le_mul_of_nonneg_left h (sq_nonneg (q a b : ℝ)) using 1 <;> ring

theorem P_coarse (a b : ℕ) (hb : 0 < b) :
    4 * (q a b : ℝ)^2 ≤ P a b * ((2^b * (a+b).choose b * (a+b+1) : ℕ) : ℝ) := by
  have he : (W a b 0 : ℝ) ≤ 2^b/2 := by
    have h : (W a b 0 : ℝ) ≤ (((2:ℚ)^b / 2 : ℚ) : ℝ) :=
      Rat.cast_le.mpr (W_bounds a b 0 hb (by decide)).2
    push_cast at h
    exact h
  have hp : 0 ≤ P a b := by unfold P; positivity
  have h := (P_bound a b hb).trans
    (mul_le_mul_of_nonneg_left he (by positivity))
  push_cast at h ⊢
  linarith

theorem explicit (a b : ℕ) (hb : 0 < b) :
    (16/9 : ℝ)^(a+b) / (8*((a+b : ℕ) + 1 : ℝ)^9) < P a b := by
  have hq : (0:ℝ) < q a b := by exact_mod_cast (r a b).den_pos
  have hc : (0:ℝ) < (a+b).choose b := by exact_mod_cast Nat.choose_pos (by omega : b ≤ a+b)
  rw [div_pow, div_lt_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  have hn : (16:ℝ)^(a+b) * 2^b * (a+b).choose b ≤
      9^(a+b)*((a+b : ℕ)+1 : ℝ)^8*(q a b : ℝ)^2 := by exact_mod_cast nat_lower a b hb
  have h := P_coarse a b hb
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add _ 1,
    Nat.cast_one] at h
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (2:ℝ)^b * (a+b).choose b)
  calc
    _ = (16:ℝ)^(a+b) * 2^b * (a+b).choose b := by ring
    _ ≤ _ := hn
    _ < 8*(9:ℝ)^(a+b)*((a+b : ℕ)+1 : ℝ)^8*(4*(q a b : ℝ)^2) := by
      have : 0 < (9:ℝ)^(a+b)*((a+b : ℕ)+1 : ℝ)^8*(q a b : ℝ)^2 := by positivity
      linarith
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_left h
        (by positivity : 0 ≤ 8*(9:ℝ)^(a+b)*((a+b : ℕ)+1 : ℝ)^8) using 1
      ring

theorem growth (n : ℕ) (h : 100 ≤ n) : 9^n * (8*(n+1)^9) < 16^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have ht : 101*(n+1+1) ≤ 102*(n+1) := by omega
    have hu : 9*(n+1+1)^9 ≤ 16*(n+1)^9 := by
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 101^9)
      calc
        _ = 9*(101*(n+1+1))^9 := by ring
        _ ≤ 9*(102*(n+1))^9 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)
        _ = (9*102^9)*(n+1)^9 := by ring
        _ ≤ (16*101^9)*(n+1)^9 := Nat.mul_le_mul_right _ (by decide)
        _ = _ := by ring
    calc
      _ = (9^n*8)*(9*(n+1+1)^9) := by ring
      _ ≤ (9^n*8)*(16*(n+1)^9) := Nat.mul_le_mul_left _ hu
      _ = 9^n*(8*(n+1)^9)*16 := by ring
      _ < 16^n*16 := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ = _ := by ring

theorem unique (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (h : P a b ≤ 1) :
    a = 1 ∧ b = 1 := by
  have hl : a+b < 100 := by
    by_contra! hn
    have he := (explicit a b hb).trans_le h
    rw [div_pow, div_lt_iff₀ (by positivity), div_lt_iff₀ (by positivity), one_mul, mul_comm (8 * _)] at he
    have hg := growth (a+b) hn
    exact (lt_asymm he) (by exact_mod_cast hg)
  by_contra! hn
  have hc := finite a b ha hb (by omega) hl
  rcases hc with hc|hc
  · have ht := (P_coarse a b hb).trans (mul_le_mul_of_nonneg_right h (by positivity))
    rw [one_mul] at ht
    exact hc.not_ge (by exact_mod_cast ht)
  · have ht := (P_bound a b hb).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
        (by exact_mod_cast (W_pos a b 0 hb (by decide)).le))
    rw [one_mul] at ht
    exact hc.not_ge (by exact_mod_cast ht)

theorem classification (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ((r a b).den : ℝ)^2 * |π - (r a b : ℝ)| ≤ 1 ↔ a = 1 ∧ b = 1 ∧ r a b = 4 := by
  have hr : r 1 1 = 4 := by decide +kernel
  constructor
  · intro h
    obtain ⟨rfl,rfl⟩ := unique a b ha hb h
    exact ⟨rfl,rfl,hr⟩
  · rintro ⟨rfl,rfl,_⟩
    rw [hr, show (4:ℚ).den = 1 by decide]
    norm_num
    rw [abs_le]
    constructor <;> linarith [pi_gt_three, pi_lt_four]

end PiWallis
