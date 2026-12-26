/- Adapted from Mick Darling, PiExchangeComplexity, ebcafabf (Apache-2.0).
The gap D is now polynomial in W. -/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace PiExchange
open Real

def H (a : ℕ) := 2 ^ a
def W (a : ℕ) := 2 ^ (a+6)
def dim (a : ℕ) := 100 * (a+6) * W a ^ 2
def sig (a : ℕ) : ℚ := 1 / (100 * ((dim a : ℚ) + 1))
def mult (n : ℕ) := 2 * (n+2) ^ (n+2) * (1 + (n+2) * (100*(n+1))) ^ (n+2)
def D (a : ℕ) := W a ^ 240
def ell (a : ℕ) := Nat.clog 2 (8 * D a)
noncomputable def u (a : ℕ) : ℝ := 1 / (H a : ℝ)
noncomputable def t (a : ℕ) : ℝ := 1 / (W a : ℝ)

theorem Hpos (a : ℕ) : 0 < H a := by unfold H; positivity
theorem W_eq (a : ℕ) : W a = 64 * H a := by simp [W,H,pow_add,mul_comm]
theorem W64 (a : ℕ) : 64 ≤ W a := by rw [W_eq]; have := Hpos a; omega
theorem dim_pos (a : ℕ) : 0 < dim a := by have := W64 a; unfold dim; positivity
theorem dim_bounds (a : ℕ) : W a ^ 2 ≤ dim a ∧ dim a ≤ W a ^ 4 := by
  have h : 100 * (a+6) ≤ W a ^ 2 := by
    unfold W
    induction a with
    | zero => norm_num
    | succ a ih =>
      rw [show a+1+6 = a+6+1 by omega, pow_succ 2 (a+6), mul_pow]
      omega
  unfold dim
  constructor
  · exact Nat.le_mul_of_pos_left _ (by omega)
  · rw [show W a ^ 4 = W a ^ 2 * W a ^ 2 by ring]
    exact Nat.mul_le_mul_right _ h

theorem t_bounds (a : ℕ) : 0 < t a ∧ t a ≤ 1/64 ∧ u a = 64*t a := by
  have hw : (64 : ℝ) ≤ W a := by exact_mod_cast W64 a
  have hp : (0 : ℝ) < H a := by exact_mod_cast Hpos a
  unfold t u
  refine ⟨by positivity, one_div_le_one_div_of_le (by norm_num) hw, ?_⟩
  rw [W_eq, Nat.cast_mul]; norm_num; field_simp

theorem mult_pos (n : ℕ) : 1 ≤ mult n := by
  change 0 < mult n
  unfold mult
  positivity

theorem D_large (a : ℕ) : W a ^ 10 < D a ∧ H a ≤ D a := by
  have hw := W64 a
  have h : W a ^ 10 < D a := pow_lt_pow_right₀ (by omega : 1 < W a) (by decide : 10 < 240)
  refine ⟨h, le_trans ?_ h.le⟩
  exact le_trans (by rw [W_eq]; omega : H a ≤ W a) (Nat.le_self_pow (by decide) _)

theorem ell_spec (a : ℕ) : 8 * D a ≤ 2 ^ ell a :=
  (Nat.clog_le_iff_le_pow Nat.one_lt_two).mp le_rfl

private theorem logW (a : ℕ) : log (W a) ≤ (a : ℝ) + 6 := by
  rw [W,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_add,Nat.cast_ofNat]
  exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])

theorem scale_mass (a : ℕ) : 100 * log (W a) ≤ dim a * t a ^ 2 := by
  have hp : (0 : ℝ) < W a := by exact_mod_cast (by have := W64 a; omega : 0 < W a)
  refine le_trans (mul_le_mul_of_nonneg_left (logW a) (by norm_num : (0:ℝ) ≤ 100)) ?_
  unfold dim t
  push_cast
  field_simp
  exact le_rfl

theorem scale_decay (a : ℕ) (z : ℝ) (hz : 0 < z) (h : z ≤ 1 - t a ^ 2) :
    z ^ dim a ≤ 1 / (W a : ℝ) ^ 100 := by
  have hw : (64 : ℝ) ≤ W a := by exact_mod_cast W64 a
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_div (by norm_num) (by positivity), Real.log_one, Real.log_pow, Real.log_pow]
  norm_num
  have hl := Real.log_le_sub_one_of_pos hz
  linarith [mul_le_mul_of_nonneg_left (show log z ≤ -(t a)^2 by linarith)
    (Nat.cast_nonneg (α := ℝ) (dim a)), scale_mass a]

theorem scale_growth (a : ℕ) (z : ℝ) (h : 1 + t a ^ 2 / 2 ≤ z) :
    (W a : ℝ) ^ 25 ≤ z ^ dim a := by
  have ht := (t_bounds a).2.1
  have htp := (t_bounds a).1
  have hw : (64 : ℝ) ≤ W a := by exact_mod_cast W64 a
  have hz : 0 < z := by linarith [sq_nonneg (t a)]
  have hl : t a ^ 2 / 4 ≤ log z := by
    have hx := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
    rw [Real.log_inv] at hx
    have hy : z⁻¹ ≤ 1 - t a ^ 2 / 4 := by
      rw [inv_le_iff_one_le_mul₀ hz]
      have tt : t a ^ 2 ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ 1 - t a ^ 2 / 4 by linarith),
        mul_le_mul_of_nonneg_right tt (sq_nonneg (t a))]
    linarith
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow, Real.log_pow]; norm_num
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (dim a)), scale_mass a]

end PiExchange
