module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp

@[expose] public section

/-!
The real estimate for Backhouse's integral.  The polynomial data are over ℤ.
The rational below is reduced by ℚ itself.  No bound on its denominator
is part of the real estimate.
-/

noncomputable section
namespace PiFractions

open Real Filter MeasureTheory
open scoped Nat

/-- Integrate a supplied integer quotient polynomial coefficient by coefficient. -/
def fraction (L : ℕ) (s : ℕ → ℤ) (c : ℤ) : ℚ :=
  -4 * (∑ k ∈ Finset.range L, (s k : ℚ) / ((k : ℚ) + 1)) / (c : ℚ)

def DividesOut (A b : ℕ) (s : ℕ → ℤ) (c : ℤ) : Prop :=
  ∀ x : ℝ, x^A * (1-x)^(2*b) =
    (1+x^2) * (∑ k ∈ Finset.range (A+2*b), (s k : ℝ) * x^k) + (c : ℝ)

def kernel (A B : ℕ) (x : ℝ) := x^A * (1-x)^B / (1+x^2)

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

theorem kernel_bound (A B : ℕ) :
    1 / (((A+B : ℕ) : ℝ)+1) / ((A+B).choose B : ℝ) ≤
      2 * ∫ x in (0:ℝ)..1, kernel A B x := by
  rw [← beta_unit, ← intervalIntegral.integral_const_mul]
  have hcont : Continuous (kernel A B) := by
    unfold kernel
    exact (show Continuous (fun x : ℝ => x^A * (1-x)^B) by fun_prop).div
      (show Continuous (fun x : ℝ => 1+x^2) by fun_prop) (fun x => by dsimp; positivity)
  refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ ?_
  · exact (show Continuous (fun x : ℝ => x^A * (1-x)^B) by fun_prop).intervalIntegrable _ _
  · exact (continuous_const.mul hcont).intervalIntegrable _ _
  intro x hx
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2
  unfold kernel
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 1+x^2), mul_comm 2]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg (pow_nonneg hx0 _)
    (pow_nonneg (sub_nonneg.mpr hx1) _))

theorem quotient_integral {A b : ℕ} {s : ℕ → ℤ} {c : ℤ}
    (hp : DividesOut A b s c) :
    (∫ x in (0:ℝ)..1, kernel A (2*b) x) =
      (∑ k ∈ Finset.range (A+2*b), (s k : ℝ) / ((k : ℝ)+1)) + c * (π / 4) := by
  let f (k : ℕ) (x : ℝ) := (s k : ℝ) * x^k
  let g (x : ℝ) := 1 / (1+x^2)
  have hf (k : ℕ) : Continuous (f k) := by unfold f; fun_prop
  have hg : Continuous g := by
    unfold g
    exact continuous_const.div (show Continuous (fun x : ℝ => 1+x^2) by fun_prop)
      (fun x => by change (1 + x^2 : ℝ) ≠ 0; positivity)
  have hfun : kernel A (2*b) = fun x =>
      (∑ k ∈ Finset.range (A+2*b), f k x) + (c : ℝ) * g x := by
    funext x
    unfold kernel f g
    rw [hp x]
    have h : 1+x^2 ≠ 0 := by positivity
    field_simp
  have hsum : Continuous (fun x => ∑ k ∈ Finset.range (A+2*b), f k x) :=
    continuous_finsetSum _ (fun i _ => hf i)
  have hg' : Continuous (fun x => (c : ℝ) * g x) := continuous_const.mul hg
  rw [hfun]
  dsimp only
  rw [intervalIntegral.integral_add
    (hsum.intervalIntegrable _ _) (hg'.intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (fun i _ => (hf i).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  unfold f g
  simp only [intervalIntegral.integral_const_mul, integral_pow, one_pow,
    zero_pow (Nat.succ_ne_zero _), sub_zero, integral_one_div_one_add_sq,
    Real.arctan_one, Real.arctan_zero]
  simp [div_eq_mul_inv]

/-- The normalization keeps both the sign of the residue and the actual reduced fraction. -/
theorem error_identity {A b : ℕ} {s : ℕ → ℤ} {c : ℤ}
    (hp : DividesOut A b s c) (hc : |(c : ℝ)| = 2^b) :
    2^b * |π - (fraction (A+2*b) s c : ℝ)| =
      4 * ∫ x in (0:ℝ)..1, kernel A (2*b) x := by
  have hc0 : (c : ℝ) ≠ 0 := abs_pos.mp (hc.symm ▸ (by positivity : (0:ℝ) < 2^b))
  have hpos := kernel_bound A (2*b)
  have hn : 0 ≤ ∫ x in (0:ℝ)..1, kernel A (2*b) x := by
    linarith [show 0 ≤ (1:ℝ) / (((A+2*b : ℕ) : ℝ)+1) / ((A+2*b).choose (2*b) : ℝ) by positivity]
  rw [← hc, ← abs_mul]
  have hi : (c : ℝ) * (π - (fraction (A+2*b) s c : ℝ)) =
      4 * ∫ x in (0:ℝ)..1, kernel A (2*b) x := by
    rw [quotient_integral hp, fraction]
    push_cast
    field_simp
    ring
  rw [hi, abs_of_nonneg (mul_nonneg (by norm_num) hn)]

/-- A single term of the binomial expansion works uniformly in the shape of the integral. -/
theorem binomial_budget (A b : ℕ) {w : ℝ} (hw : 0 < w) (h6 : 1 ≤ 2*w^6) :
    (((A+2*b).choose (2*b) : ℝ))^3 ≤ (2:ℝ)^b * ((1+w)^3)^(A+2*b) := by
  let L := A+2*b
  have ht : w^(2*b) * (L.choose (2*b) : ℝ) ≤ (1+w)^L := by
    rw [add_comm, add_pow]
    have h := Finset.single_le_sum
      (f := fun k => w^k * (1:ℝ)^(L-k) * (L.choose k : ℝ))
      (fun k (_ : k ∈ Finset.range (L+1)) => by positivity)
      (Finset.mem_range.mpr (by dsimp [L]; omega : 2*b < L+1))
    simpa only [one_pow, mul_one] using h
  have hq : 1 ≤ (2:ℝ)^b * (w^(2*b))^3 := by
    have ht' := one_le_pow₀ h6 (n := b)
    rw [mul_pow, ← pow_mul] at ht'
    rw [← pow_mul, show 2*b*3 = 6*b by omega]
    exact ht'
  calc
    _ ≤ ((2:ℝ)^b * (w^(2*b))^3) * (L.choose (2*b) : ℝ)^3 :=
      le_mul_of_one_le_left (by positivity) hq
    _ = 2^b * (w^(2*b) * (L.choose (2*b) : ℝ))^3 := by ring
    _ ≤ 2^b * ((1+w)^L)^3 := by gcongr
    _ = _ := by rw [← pow_mul, ← pow_mul, mul_comm L 3]

/-- The same q occurs in the arithmetic budget and the normalized error.
No approximability assumption, asymptotic estimate or prime-counting theorem is used here. -/
theorem product_budget {A b : ℕ} {s : ℕ → ℤ} {c : ℤ}
    (hp : DividesOut A b s c) (hc : |(c : ℝ)| = 2^b)
    {w : ℝ} (hw : 0 < w) (h6 : 1 ≤ 2*w^6) :
    let r := fraction (A+2*b) s c
    let q : ℝ := r.den
    2 * (q * ((A+2*b).choose (2*b) : ℝ) / 2^b)^2 ≤
      q^2 * |π - (r : ℝ)| * (((A+2*b : ℕ) : ℝ)+1) * ((1+w)^3)^(A+2*b) := by
  let L := A+2*b
  let C : ℝ := (L.choose (2*b) : ℝ)
  let r := fraction L s c
  let q : ℝ := r.den
  have hC : 0 < C := Nat.cast_pos.mpr (Nat.choose_pos (by dsimp [L]; omega))
  have hL : 0 < (L : ℝ)+1 := by positivity
  have hpow : 0 < (2:ℝ)^b := by positivity
  have he : 2 ≤ (2:ℝ)^b * |π - (r : ℝ)| * ((L : ℝ)+1) * C := by
    have eq : (2:ℝ)^b * |π - (r : ℝ)| = 4 * ∫ x in (0:ℝ)..1, kernel A (2*b) x :=
      error_identity hp hc
    have hk : 1 / ((L : ℝ)+1) / C ≤ 2 * ∫ x in (0:ℝ)..1, kernel A (2*b) x :=
      kernel_bound A (2*b)
    rw [div_le_iff₀ hC, div_le_iff₀ hL] at hk
    rw [eq]
    linarith
  have hb : C^3 ≤ 2^b * ((1+w)^3)^L := binomial_budget A b hw h6
  change 2 * (q*C / 2^b)^2 ≤ q^2 * |π - (r : ℝ)| * ((L : ℝ)+1) * ((1+w)^3)^L
  calc
    _ ≤ (2^b * |π - (r : ℝ)| * ((L : ℝ)+1) * C) * (q*C / 2^b)^2 :=
      mul_le_mul_of_nonneg_right he (sq_nonneg _)
    _ = q^2 * |π - (r : ℝ)| * ((L : ℝ)+1) * (C^3 / 2^b) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hpow).mpr (by rwa [mul_comm]))
      (by positivity)

def weight : ℝ := (1/2 : ℝ) ^ (1/6 : ℝ)
def gap : ℝ := 2 - 3 * log (1 + weight)

theorem weight_pos : 0 < weight := by unfold weight; positivity

theorem weight_six : weight^6 = 1/2 := by
  unfold weight
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2)]
  norm_num

theorem gap_lower : 1/12 < gap := by
  have hsmall : weight < 891/1000 := by
    by_contra! hw
    have h : (891/1000:ℝ)^6 ≤ weight^6 := by gcongr
    rw [weight_six] at h
    norm_num at h
  have hpos := weight_pos
  have hb : (1 + weight)^3 < exp (2 - 1/12) := by
    rw [show (2 - 1/12 : ℝ) = (2:ℕ) * 1 + -(1/12) by norm_num, exp_add, exp_natCast_mul]
    have ht : 11/12 ≤ exp (-(1/12)) := by linarith [add_one_le_exp (-(1/12))]
    calc
      _ < (1+891/1000:ℝ)^3 := by gcongr
      _ < (2.7182818283:ℝ)^2 * (11/12) := by norm_num
      _ ≤ _ := by gcongr; exact exp_one_gt_d9.le
  have hh := (Real.log_lt_iff_lt_exp (by positivity : 0 < (1+weight)^3)).mpr hb
  rw [Real.log_pow] at hh
  norm_num at hh
  unfold gap
  linarith

/-- Finite lower bound with a real arithmetic loss E. It suffices to prove
the displayed denominator inequality with E=o(A+2b) uniformly. -/
theorem normalized_bound {A b : ℕ} {s : ℕ → ℤ} {c : ℤ}
    (hp : DividesOut A b s c) (hc : |(c : ℝ)| = 2^b) {E : ℝ}
    (harith : exp (((A+2*b : ℕ) : ℝ) - E) ≤
      ((fraction (A+2*b) s c).den : ℝ) * ((A+2*b).choose (2*b) : ℝ) / 2^b) :
    let r := fraction (A+2*b) s c
    2 * exp (gap * ((A+2*b : ℕ) : ℝ) - 2*E) / (((A+2*b : ℕ) : ℝ)+1) ≤
      (r.den : ℝ)^2 * |π - (r : ℝ)| := by
  let L := A+2*b
  let r := fraction L s c
  let q : ℝ := r.den
  have hd := product_budget hp hc weight_pos (by rw [weight_six]; norm_num)
  have hw := weight_pos
  have he : exp (gap * (L : ℝ) - 2*E) * ((1+weight)^3)^L =
      (exp ((L : ℝ)-E))^2 := by
    rw [show ((1+weight)^3)^L = exp ((L:ℝ) * log ((1+weight)^3)) by
      rw [Real.exp_natCast_mul, Real.exp_log (by positivity)], Real.log_pow,
      ← Real.exp_add, ← Real.exp_natCast_mul]
    unfold gap
    congr 1
    push_cast
    ring
  change 2 * exp (gap * (L : ℝ) - 2*E) / ((L:ℝ)+1) ≤ q^2 * |π - (r : ℝ)|
  rw [div_le_iff₀ (by positivity : 0 < (L:ℝ)+1)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((1+weight)^3)^L)
  rw [mul_assoc 2, he]
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le harith 2)
    (by norm_num : (0:ℝ) ≤ 2)) hd

/-- Uniform in the two exponents. A loss of L/48 in the arithmetic
bound suffices to force escape above any prescribed product. -/
theorem eventually_exceeds (K : ℝ) :
    ∃ L₀ : ℕ, ∀ (A b : ℕ) (s : ℕ → ℤ) (c : ℤ), L₀ ≤ A+2*b →
      DividesOut A b s c → |(c : ℝ)| = 2^b →
      let r := fraction (A+2*b) s c
      exp (((A+2*b : ℕ) : ℝ) - ((A+2*b : ℕ) : ℝ) / 48) ≤
        (r.den : ℝ) * ((A+2*b).choose (2*b) : ℝ) / 2^b →
      K < (r.den : ℝ)^2 * |π - (r : ℝ)| := by
  have hu : 1 < exp (1/24) := one_lt_exp_iff.mpr (by norm_num)
  have ht : Tendsto (fun n : ℕ => ((n : ℝ)+1) / exp (1/24)^n) atTop (nhds 0) := by
    simpa only [pow_one, pow_zero, zero_add, ← add_div] using
      (tendsto_pow_const_div_const_pow_of_one_lt 1 hu).add
        (tendsto_pow_const_div_const_pow_of_one_lt 0 hu)
  have hf : ∀ᶠ n : ℕ in atTop, K * (((n:ℝ)+1) / exp (1/24)^n) < 2 :=
    (show Tendsto (fun n : ℕ => K * (((n:ℝ)+1) / exp (1/24)^n)) atTop (nhds 0) by
      simpa only [mul_zero] using ht.const_mul K).eventually (gt_mem_nhds (by norm_num))
  obtain ⟨L₀, hL⟩ := eventually_atTop.1 hf
  refine ⟨L₀, fun A b s c h hp hc ha => ?_⟩
  apply lt_of_lt_of_le _ (normalized_bound hp hc ha)
  let L := A+2*b
  have hf' := hL _ h
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), ← exp_natCast_mul] at hf'
  apply (lt_div_iff₀ (by positivity)).mpr
  refine lt_of_lt_of_le hf' (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  have hj := mul_le_mul_of_nonneg_right gap_lower.le (Nat.cast_nonneg (α := ℝ) L)
  change (L:ℝ) * (1/24) ≤ gap * L - 2*(L/48 : ℝ)
  linarith

/-- The original first row is a concrete instance with positive exponents. -/
def firstCoeffs : ℕ → ℤ := fun k => [4, 0, -4, 0, 5, -4, 1].getD k 0

theorem dalzell_row :
    DividesOut 4 2 firstCoeffs (-4) ∧ |((-4 : ℤ) : ℝ)| = 2^2 ∧
    fraction 8 firstCoeffs (-4) = 22/7 := by
  refine ⟨fun x => ?_, by norm_num, ?_⟩
  · norm_num [firstCoeffs, Finset.sum_range_succ, List.getD]
    ring
  · norm_num [fraction, firstCoeffs, Finset.sum_range_succ, List.getD]

end PiFractions
