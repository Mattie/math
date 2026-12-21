module

public import Walk

@[expose] public section

set_option autoImplicit false
open MeasureScout
noncomputable section
namespace FibFrame

private theorem finish_algebra (w : Values ℚ) (x y z r : ℚ)
    (hz : w.Y 4 * z = w.Z 4 * y - w.B 4 * x)
    (hr : w.Y 5 * r = w.Z 5 * z - w.B 5 * y) :
    w.finish.act (x,y) = (w.Y 4 * w.Y 5) •
      (z + w.lucas 7 13 * y - x, r + w.lucas 7 13 * z - y) := by
  apply Prod.ext <;> simp only [Values.finish,Block.act,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  · linear_combination -w.Y 5 * hz
  · linear_combination -(w.Z 5 + w.lucas 7 13 * w.Y 5) * hz - w.Y 4 * hr

theorem stage_finish (m : ℕ) (hm : 2 ∣ m) (u v : ℚ) :
    (orbit m).finish.act (stage m 12 2 u v) =
      ((orbit m).Y 4 * (orbit m).Y 5) • stage (m+2) 0 0 u v := by
  let U (j : ℕ) := row (6*m+12) (m/2) (m+j) (test u v)
  have h₄ : (orbit m).Y 4 * U 4 = (orbit m).Z 4 * U 3 - (orbit m).B 4 * U 2 :=
    stage_next m 2 hm u v
  have h₅ : (orbit m).Y 5 * U 5 = (orbit m).Z 5 * U 4 - (orbit m).B 5 * U 3 :=
    stage_next m 3 hm u v
  have he (k : ℕ) : (stage (m+2) 0 k u v).1 =
      U (k+4) + (orbit m).lucas 7 13 * U (k+3) - U (k+2) := by
    have H := row_height (6*m+12) (m/2) (m+2+k) (by omega) (test u v)
    rw [show 6*m+12+2*(m/2)+1=7*m+13 by omega,
      show m+2+k+2=m+(k+4) by omega, show m+2+k+1=m+(k+3) by omega] at H
    simp only [stage,U,orbit,s7,Nat.add_zero]
    rw [show 6*(m+2)=6*m+12 by omega, show (m+2)/2=m/2+1 by omega,
      show m+(k+2)=m+2+k by omega]
    exact H
  have hpair : stage (m+2) 0 0 u v =
      (U 4 + (orbit m).lucas 7 13 * U 3 - U 2, U 5 + (orbit m).lucas 7 13 * U 4 - U 3) :=
    Prod.ext (he 0) (he 1)
  rw [hpair]
  exact finish_algebra (orbit m) _ _ _ _ h₄ h₅

theorem stage_tail (m : ℕ) (hm : 2 ∣ m) (u v : ℚ) :
    (orbit m).tail.act (stage m 12 0 u v) =
      (orbit m).tailDen • stage (m+2) 0 0 u v := by
  rw [Values.tail, Block.act_mul, stage_advance m 0 hm, Block.act_smul, Block.act_mul,
    stage_advance m 1 hm, Block.act_smul, stage_finish m hm, Values.tailDen, mul_smul,
    mul_smul,mul_smul,mul_smul]

/-- Raw transfer with the two final slope-seven factors still present.
The formula is simultaneous for both signs of the orbit point. -/
theorem stride (m : ℕ) (hm : 2 ∣ m) (u v : ℚ) :
    (orbit m).denProd 12 • ((orbit m).transfer.act (stage m 0 0 u v)) =
      (orbit m).bigP • stage (m+2) 0 0 u v := by
  rw [Values.transfer, Block.act_mul, ← Block.act_smul, stage_walk m 12 hm,
    Block.act_smul,stage_tail m hm, Values.bigP, mul_smul]

theorem orbit_ne (m j k : ℕ) (hk : 0 < k) : (orbit m).fib j k ≠ 0 :=
  mul_ne_zero (e_ne _) (Fpos (by omega : 0 < j*m+k)).ne'

theorem den_ne (m i : ℕ) : (orbit m).denProd i ≠ 0 := by
  induction i with
  | zero => exact one_ne_zero
  | succ i ih => exact mul_ne_zero (orbit_ne m 7 (i+1) (by omega)) ih

theorem num_ne (m i : ℕ) : (orbit m).numProd i ≠ 0 := by
  induction i with
  | zero => exact one_ne_zero
  | succ i ih => exact mul_ne_zero (mul_ne_zero (orbit_ne m 6 (i+1) (by omega))
      (orbit_ne m 8 (i+2) (by omega))) ih

theorem Y_ne (m j : ℕ) : (orbit m).Y j ≠ 0 := orbit_ne m 8 (12+j) (by omega)

theorem bigP_ne (m : ℕ) : (orbit m).bigP ≠ 0 :=
  mul_ne_zero (num_ne m 12) (mul_ne_zero (mul_ne_zero (Y_ne m 2) (Y_ne m 3))
    (mul_ne_zero (Y_ne m 4) (Y_ne m 5)))

theorem stride_div (m : ℕ) (hm : 2 ∣ m) (u v : ℚ) :
    (orbit m).transfer.act (stage m 0 0 u v) =
      ((orbit m).bigP / (orbit m).denProd 12) • stage (m+2) 0 0 u v := by
  rw [div_eq_inv_mul,mul_smul,← stride m hm, inv_smul_smul₀ (den_ne m 12)]

end FibFrame
