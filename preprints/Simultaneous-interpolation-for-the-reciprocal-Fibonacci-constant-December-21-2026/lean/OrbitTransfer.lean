module

public import Stride
public import Binet

@[expose] public section

set_option autoImplicit false
open MeasureScout
open scoped goldenRatio
noncomputable section
namespace FibFrame

def ratio (m : ℕ) : ℚ := (orbit m).bigP / (orbit m).denProd 12

theorem ratio_ne (m : ℕ) : ratio m ≠ 0 := div_ne_zero (bigP_ne m) (den_ne m 12)

variable {K : Type*} [Field K] [CharZero K]
def column (K : Type*) [Field K] [CharZero K] (m : ℕ) (u v : ℚ) : K × K :=
  Prod.map (Rat.castHom K) (Rat.castHom K) (stage m 0 0 u v)

theorem chart_stride {α : K} (hα : α^2=α+1) (m : ℕ) (hm : 2 ∣ m) (u v : ℚ) :
    (chart α (point α m)).transfer.act (column K m u v) =
      (ratio m:K) • column K (m+2) u v := by
  have he := congrArg (Prod.map (Rat.castHom K) (Rat.castHom K)) (stride_div m hm u v)
  rw [Block.map_act,Values.map_transfer,Block.map_smul] at he
  rw [chart_orbit hα m hm]
  exact he

theorem lg_orbit (m i j : ℕ) : lg ((orbit m).fib i j) = lg (F (i*m+j)) := by
  rw [← lg_abs, ← lg_abs (F _)]
  simp [orbit,e,abs_mul]

theorem num_log (m i : ℕ) : lg ((orbit m).numProd i) ≤ i * (14*(m:ℝ)+i) := by
  induction i with
  | zero => simp [Values.numProd,lg]
  | succ i ih =>
    have hx := orbit_ne m 6 (i+1) (by omega)
    have hy := orbit_ne m 8 (i+2) (by omega)
    rw [Values.numProd,lg_mul (mul_ne_zero hx hy) (num_ne m i), lg_mul hx hy,
      lg_orbit,lg_orbit]
    have h₁ := (lg_F (by omega : 0 < 6*m+(i+1))).2
    have h₂ := (lg_F (by omega : 0 < 8*m+(i+2))).2
    push_cast at h₁ h₂ ⊢
    linarith only [ih,h₁,h₂]

theorem den_log (m i : ℕ) : i * (7*(m:ℝ)-2) ≤ lg ((orbit m).denProd i) := by
  induction i with
  | zero => simp [Values.denProd,lg]
  | succ i ih =>
    rw [Values.denProd,lg_mul (orbit_ne m 7 (i+1) (by omega)) (den_ne m i), lg_orbit]
    have h := (lg_F (by omega : 0 < 7*m+(i+1))).1
    push_cast at h ⊢
    linarith only [ih,h,Nat.cast_nonneg (α := ℝ) i]

theorem tail_log (m : ℕ) : lg ((orbit m).tailDen) ≤ 32*(m:ℝ)+58 := by
  have hy (j : ℕ) : lg ((orbit m).Y j) ≤ 8*(m:ℝ)+11+j := by
    rw [Values.Y,lg_orbit]
    have h := (lg_F (by omega : 0 < 8*m+(12+j))).2
    push_cast at h
    linarith
  rw [Values.tailDen,lg_mul (mul_ne_zero (Y_ne m 2) (Y_ne m 3))
      (mul_ne_zero (Y_ne m 4) (Y_ne m 5)),lg_mul (Y_ne m 2) (Y_ne m 3),
      lg_mul (Y_ne m 4) (Y_ne m 5)]
  have h₂ := hy 2
  have h₃ := hy 3
  have h₄ := hy 4
  have h₅ := hy 5
  norm_num at h₂ h₃ h₄ h₅
  linarith only [h₂,h₃,h₄,h₅]

/-- Natural logarithmic cost at one embedding, before the Laurent shift. -/
theorem ratio_log (m : ℕ) : Real.log |(ratio m:ℝ)| ≤ (116*m+226)*Real.log φ := by
  rw [Real.log_abs, ← div_le_iff₀ (Real.log_pos Real.one_lt_goldenRatio)]
  change lg (ratio m) ≤ _
  rw [ratio,lg_div (bigP_ne m) (den_ne m 12),Values.bigP,lg_mul (num_ne m 12)
    (show (orbit m).tailDen ≠ 0 from mul_ne_zero (mul_ne_zero (Y_ne m 2) (Y_ne m 3))
      (mul_ne_zero (Y_ne m 4) (Y_ne m 5)))]
  have hn := num_log m 12
  have hd := den_log m 12
  norm_num at hn hd
  linarith only [hn, hd, tail_log m]

end FibFrame
