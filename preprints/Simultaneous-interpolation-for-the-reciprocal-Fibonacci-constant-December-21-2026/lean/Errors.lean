module

public import Tail

@[expose] public section

set_option autoImplicit false
open Finset MeasureScout
open scoped goldenRatio
noncomputable section
namespace FibFrame

theorem from_lg {x : ℚ} {b : ℝ} (h : lg x ≤ b) : |(x:ℝ)| ≤ phiExp b := by
  by_cases hx : x = 0
  · rw [hx, Rat.cast_zero, abs_zero]; exact (Real.exp_pos _).le
  rw [← lg_abs] at h
  have H := phiExp_mono h
  unfold phiExp lg at H
  rw [div_mul_cancel₀ _ (Real.log_pos Real.one_lt_goldenRatio).ne',
    Rat.cast_abs, Real.exp_log (abs_pos.mpr (by exact_mod_cast hx))] at H
  exact H

theorem small_ratio (a h t j : ℕ) (hh : 2 ≤ h) :
    |(term a h t (j+1) : ℝ)| ≤ |(term a h t j : ℝ)| * (1/4) := by
  let q := F (a+j+1) / F (j+1) * (F (a+t+j+1) / F (a+2*h+t+(a+1+j)+1))
  have hf (l : ℕ) := (Fpos (Nat.succ_pos l)).ne'
  have hq : lg q ≤ -3 := by
    unfold q
    rw [lg_mul (div_ne_zero (hf _) (hf _)) (div_ne_zero (hf _) (hf _)),
      lg_div (hf _) (hf _), lg_div (hf _) (hf _)]
    have h₁ := (lg_F (Nat.succ_pos (a+j))).2
    have h₂ := (lg_F (Nat.succ_pos j)).1
    have h₃ := (lg_F (Nat.succ_pos (a+t+j))).2
    have h₄ := (lg_F (Nat.succ_pos (a+2*h+t+(a+1+j)))).1
    push_cast at h₁ h₂ h₃ h₄
    linarith [show (2:ℝ) ≤ h by exact_mod_cast hh]
  have hp : phiExp (-3) ≤ 1/4 := by
    have hg : 3/2 < φ := by
      unfold Real.goldenRatio
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg 5]
    have hs : (4:ℝ) ≤ φ^3 := by
      rw [pow_succ, Real.goldenRatio_sq]; nlinarith [Real.goldenRatio_sq]
    have hm : phiExp (-3) = (φ^3)⁻¹ := by
      unfold phiExp
      rw [neg_mul, Real.exp_neg, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,
        Real.exp_natCast_mul, Real.exp_log Real.goldenRatio_pos]
    rw [hm, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hs
  rw [← Rat.cast_abs, term_ratio, Rat.cast_mul, Rat.cast_abs]
  exact mul_le_mul_of_nonneg_left
    ((le_abs_self (q : ℝ)).trans ((from_lg hq).trans hp)) (abs_nonneg _)

theorem error_sandwich (a h t : ℕ) (hh : 2 ≤ h) :
    2/3 * (lead a h t : ℝ) ≤ |err a h t| ∧ |err a h t| ≤ 4/3 * (lead a h t : ℝ) := by
  let u := fun j => (term a h t j : ℝ)
  have h₀ : |u 0| = (lead a h t : ℝ) := by
    unfold u
    rw [← Rat.cast_abs, lead_term]
  have hs : HasSum u (err a h t) := err_sum a h t
  have hb (j : ℕ) : |u j| ≤ |u 0| * (1/4:ℝ)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ← mul_assoc]
      exact (small_ratio a h t j hh).trans (mul_le_mul_of_nonneg_right ih (by norm_num))
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num : (1:ℝ)/4 < 1)).mul_left |u 0|
  have ht := (hasSum_nat_add_iff' 1).mpr hs
  have hu := (hasSum_nat_add_iff' 1).mpr hg
  have he : |err a h t - u 0| ≤ |u 0| / 3 := by
    have hu' : HasSum (fun j => |u 0| * (1/4:ℝ)^(j+1)) (|u 0| / 3) := by
      convert hu using 1
      rw [sum_range_one]
      ring
    rw [sum_range_one] at ht
    exact abs_le.mpr ⟨hasSum_le (fun j => (abs_le.mp (hb (j+1))).1) hu'.neg ht,
      hasSum_le (fun j => (abs_le.mp (hb (j+1))).2) ht hu'⟩
  have h₁ := abs_abs_sub_abs_le_abs_sub (err a h t) (u 0)
  rw [← h₀]
  constructor <;> linarith [(abs_le.mp (h₁.trans he)).1, (abs_le.mp (h₁.trans he)).2]

theorem lead_log (a h t : ℕ) :
    lg (lead a h t) ≤ -((a:ℝ)+2*h)*(a+t) + 1 := by
  rw [lead, lg_div (mul_ne_zero (fac_ne _) (fac_ne _)) (fac_ne _),
    lg_mul (fac_ne _) (fac_ne _)]
  have h₁ := (lg_ff (a+2*h)).2
  have h₂ := (lg_ff (a+t)).2
  have h₃ := (lg_ff (a+2*h+t+(a+1))).1
  unfold facF tri at *
  push_cast at *
  linarith

theorem error_upper (n i : ℕ) (hn : 2 ∣ n) (hn' : 4 ≤ n) :
    |err (6*n) (n/2) (n+i)| ≤ phiExp (-49*(n:ℝ)^2 + 2) := by
  let a := 6*n
  let h := n/2
  let t := n+i
  have hb : lg (lead a h t) ≤ -49*(n:ℝ)^2 + 1 := by
    apply (lead_log _ _ _).trans
    have he : (2:ℝ)*h = n := by exact_mod_cast (show 2*h=n by unfold h; omega)
    rw [he]
    unfold a t
    push_cast
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) i)]
  have hm := (le_abs_self (lead a h t:ℝ)).trans (from_lg hb)
  have hφ : 4/3 ≤ φ := by
    unfold Real.goldenRatio
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg 5]
  apply (error_sandwich a h t (by unfold h; omega)).2.trans
  calc
    _ ≤ φ * phiExp (-49*(n:ℝ)^2 + 1) := mul_le_mul hφ hm
      (by exact_mod_cast (lead_pos _ _ _).le) Real.goldenRatio_pos.le
    _ = _ := by
      unfold phiExp
      rw [show -49*(n:ℝ)^2+2=1+(-49*n^2+1) by ring, add_mul 1, one_mul,
        Real.exp_add, Real.exp_log Real.goldenRatio_pos]

end FibFrame
