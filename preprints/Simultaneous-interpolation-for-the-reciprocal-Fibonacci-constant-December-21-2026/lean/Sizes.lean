module

public import BothRows
public import Errors
public import Cost

@[expose] public section

set_option autoImplicit false
open Finset Filter MeasureScout MeasureScout.Clearing MeasureScout.Savings
open scoped goldenRatio Topology
noncomputable section
namespace FibFrame

theorem weight_shift {n k : ℕ} (hn : 2 ∣ n) (hk : k ≤ 7*n) :
    weight (6*n) (n/2) (n+1) k =
      (F (14*n-k+1) / F (8*n-k+1)) * MeasureScout.weight n k := by
  rw [← weight_special hn hk]
  simp only [weight, show 6*n+2*(n/2)=7*n by omega, show 7*n+(n+1)-k=8*n-k+1 by omega,
    show 7*n+n-k=8*n-k by omega]
  apply mul_left_cancel₀ (Fpos (Nat.succ_pos (8*n-k))).ne'
  rw [mul_left_comm, rise_right, show 6*n+(8*n-k)+1=14*n-k+1 by omega, ← mul_assoc (F _),
    mul_div_cancel₀ _ (Fpos (Nat.succ_pos (8*n-k))).ne']
  ring

theorem weight_bound {n k i : ℕ} (hn : 2 ∣ n) (hk : k ≤ 7*n) (hi : i ≤ 1) :
    lg (weight (6*n) (n/2) (n+i) k) ≤ 193/4 * (n:ℝ)^2 + 27*n + 1 := by
  have hp : MeasureScout.weight n k ≠ 0 := by
    apply abs_pos.mp
    rw [weight_abs hk]
    exact div_pos (by exact_mod_cast Nat.mul_pos (ff_pos _) (ff_pos _))
      (by exact_mod_cast bot_pos n k)
  interval_cases i
  · rw [Nat.add_zero, weight_special hn hk]
    linarith [lg_weight hk, Nat.cast_nonneg (α := ℝ) n]
  · rw [weight_shift hn hk,
        lg_mul (div_ne_zero (Fpos (by omega)).ne' (Fpos (by omega)).ne') hp,
        lg_div (Fpos (by omega)).ne' (Fpos (by omega)).ne']
    have hu := (lg_F (Nat.succ_pos (14*n-k))).2
    have hl := (lg_F (Nat.succ_pos (8*n-k))).1
    rw [Nat.cast_succ,Nat.cast_sub (by omega : k ≤ 14*n)] at hu
    rw [Nat.cast_succ,Nat.cast_sub (by omega : k ≤ 8*n)] at hl
    push_cast at hu hl
    linarith [lg_weight hk]

theorem Q_upper {n i : ℕ} (hn : 2 ∣ n) (hi : i ≤ 1) :
    |(Q (6*n) (n/2) (n+i) : ℝ)| ≤
      (7*n+1:ℝ) * phiExp (193/4*(n:ℝ)^2 + 27*n + 1) := by
  simp only [Q,row,test,zero_mul,sub_zero,mul_one,show 6*n+2*(n/2)=7*n by omega,Rat.cast_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun k hk => from_lg (weight_bound hn
    (Nat.le_of_lt_succ (mem_range.mp hk)) hi))).trans
  rw [sum_const, card_range,nsmul_eq_mul]
  push_cast
  exact le_rfl

theorem multiplier_limit :
    Tendsto (fun n : ℕ => lg (multiplier n) / (n:ℝ)^2) atTop (𝓝 C) := by
  have ht : Tendsto (fun n : ℕ => lg (F (8*n+1)) / (n:ℝ)^2) atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => 8 * (n:ℝ)⁻¹) atTop (𝓝 0) := by
      have hii : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_natCast_atTop_atTop.inv_tendsto_atTop
      simpa only [mul_zero] using (tendsto_const_nhds (x := (8:ℝ))).mul hii
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    · filter_upwards [eventually_gt_atTop 0] with n hn
      apply div_nonneg _ (sq_nonneg _)
      have hl := (lg_F (Nat.succ_pos (8*n))).1
      push_cast at hl
      linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hu := (lg_F (Nat.succ_pos (8*n))).2
      push_cast at hu
      refine (div_le_div_of_nonneg_right (show lg (F (8*n+1)) ≤ 8*n by linarith) (sq_nonneg _)).trans_eq ?_
      have hp : (n:ℝ) ≠ 0 := by positivity
      field_simp
  have h := mult_asymp.add ht
  rw [add_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun n => by
    simp only [multiplier, Nat.cast_mul, ← show F (8*n+1) = (Nat.fib (8*n+1):ℚ) from rfl]
    change _ = lg (mult n * F (8*n+1)) / _
    rw [lg_mul (mult_pos n).ne' (Fpos (by omega)).ne', add_div]

theorem lead_shift (a h t : ℕ) :
    lead a h (t+1) = lead a h t * (F (a+t+1) / F (a+2*h+t+(a+1)+1)) := by
  rw [lead,lead, ← Nat.add_assoc a t 1,show a+2*h+(t+1)+(a+1)=a+2*h+t+(a+1)+1 by omega,
    fac_step (a+t), fac_step (a+2*h+t+(a+1))]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem err_shift (a h t : ℕ) (hh : 2 ≤ h) :
    |err a h (t+1)| ≤ 2 * phiExp (-(a:ℝ)-2*h) * |err a h t| := by
  have hp := (Fpos (Nat.succ_pos (a+t))).ne'
  have hq := (Fpos (Nat.succ_pos (a+2*h+t+(a+1)))).ne'
  have hu := (lg_F (Nat.succ_pos (a+t))).2
  have hl := (lg_F (Nat.succ_pos (a+2*h+t+(a+1)))).1
  push_cast at hu hl
  have h₁ := from_lg (x := F (a+t+1) / F (a+2*h+t+(a+1)+1))
    (b := -(a:ℝ)-2*h) (by rw [lg_div hp hq]; linarith)
  apply (error_sandwich a h (t+1) hh).2.trans
  rw [lead_shift, Rat.cast_mul]
  have h₂ : 0 ≤ (lead a h t : ℝ) := by exact_mod_cast (lead_pos _ _ _).le
  have h₃ : 0 ≤ phiExp (-(a:ℝ)-2*h) := (Real.exp_pos _).le
  linarith only [mul_le_mul_of_nonneg_left ((le_abs_self _).trans h₁) h₂,
    mul_le_mul_of_nonneg_left (error_sandwich a h t hh).1 h₃]

end FibFrame
