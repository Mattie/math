module

public import FibonacciBound.Weights
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/- Bounds sufficient for a quadratic rate. None of the estimates require
   an infinite product or a uniform asymptotic equivalence. -/
set_option autoImplicit false
open Finset
open scoped goldenRatio
noncomputable section
namespace MeasureScout

def lg (x : ℚ) : ℝ := Real.log (x : ℝ) / Real.log φ

theorem lg_mul {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) : lg (x*y) = lg x + lg y := by
  unfold lg
  rw [Rat.cast_mul, Real.log_mul (show (x:ℝ) ≠ 0 by exact_mod_cast hx) (show (y:ℝ) ≠ 0 by exact_mod_cast hy), add_div]

theorem lg_div {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) : lg (x/y) = lg x - lg y := by
  unfold lg
  rw [Rat.cast_div, Real.log_div (show (x:ℝ) ≠ 0 by exact_mod_cast hx) (show (y:ℝ) ≠ 0 by exact_mod_cast hy), sub_div]

theorem lg_abs (x : ℚ) : lg |x| = lg x := by
  simp [lg]

/-- A coarse but uniform bound sufficient for both rates. -/
theorem lg_F {j : ℕ} (hj : 0 < j) :
    (j:ℝ) - 2 ≤ lg (F j) ∧ lg (F j) ≤ j - 1 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have h := Real.goldenRatio_mul_fib_succ_add_fib i
  have hm : (Nat.fib i : ℝ) ≤ (Nat.fib (i+1) : ℝ) := by exact_mod_cast Nat.fib_le_fib_succ
  have hp : 0 < (Nat.fib (i+1) : ℝ) := by exact_mod_cast Nat.fib_pos.mpr hj
  have hq := Real.goldenRatio_pos
  have h1 : φ ^ (i+1) ≤ φ^2 * (Nat.fib (i+1) : ℝ) := by
    rw [Real.goldenRatio_sq]
    linarith
  have h2 : φ * (Nat.fib (i+1) : ℝ) ≤ φ ^ (i+1) := by
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.fib i)]
  have hL := Real.log_le_log (pow_pos hq (i+1)) h1
  have hU := Real.log_le_log (mul_pos hq hp) h2
  rw [Real.log_pow, Real.log_mul (pow_pos hq _).ne' hp.ne', Real.log_pow] at hL
  rw [Real.log_mul hq.ne' hp.ne', Real.log_pow] at hU
  have hlog := Real.log_pos Real.one_lt_goldenRatio
  unfold lg F
  push_cast at hL hU ⊢
  exact ⟨(le_div_iff₀ hlog).mpr (by linarith), (div_le_iff₀ hlog).mpr (by linarith)⟩

def tri (x : ℝ) := x * (x+1) / 2

theorem lg_ff (k : ℕ) :
    tri k - 2*k ≤ lg (ff k) ∧ lg (ff k) ≤ tri k - k := by
  induction k with
  | zero => norm_num [tri, ff, factU, lg]
  | succ k ih =>
    have hn : (ff k : ℚ) ≠ 0 := by exact_mod_cast (ff_pos _).ne'
    have hh : (ff (k+1):ℚ) = ff k * F (k+1) := by
      rw [cast_ff, cast_ff, prod_range_succ]
    have hi := lg_F (show 0 < k+1 by omega)
    rw [hh, lg_mul hn (Fpos (by omega)).ne']
    unfold tri at *
    push_cast at hi ⊢
    constructor <;> linarith

private theorem lg_det {i m : ℕ} (hi : i < m) :
    (m:ℝ) - i - 2 ≤ lg (det i m) ∧ lg (det i m) ≤ m - i - 1 := by
  rw [← lg_abs, det_abs hi]
  have h := lg_F (show 0 < m-i by omega)
  rwa [Nat.cast_sub hi.le] at h

theorem lg_range_det (m k : ℕ) (hk : k ≤ m) :
    k*(m:ℝ) - tri k + k - 2*k ≤ lg (∏ i ∈ range k, det i m) ∧
    lg (∏ i ∈ range k, det i m) ≤ k*(m:ℝ) - tri k := by
  induction k with
  | zero => norm_num [tri, lg]
  | succ k ih =>
    have h := ih (by omega)
    have hd := lg_det (show k < m by omega)
    have hx : ∏ i ∈ range k, det i m ≠ 0 := by
      exact prod_ne_zero_iff.mpr fun i hi => det_ne (by have := mem_range.mp hi; omega)
    rw [prod_range_succ, lg_mul hx (det_ne (by omega))]
    unfold tri at h ⊢
    push_cast
    constructor <;> linarith

theorem lg_int_det (m a k : ℕ) (hk : a+k < m) :
    k*(m:ℝ) - a*(k:ℝ) - tri k - 2*k ≤ lg (∏ i ∈ Ioc a (a+k), det i m) ∧
    lg (∏ i ∈ Ioc a (a+k), det i m) ≤ k*(m:ℝ) - a*(k:ℝ) - tri k - k := by
  induction k with
  | zero => norm_num [tri, lg]
  | succ k ih =>
    have h := ih (by omega)
    have hd := lg_det (show a+k+1 < m by omega)
    have hx : ∏ i ∈ Ioc a (a+k), det i m ≠ 0 :=
      prod_ne_zero_iff.mpr fun i hi => det_ne (by have := (mem_Ioc.mp hi).2; omega)
    have hs : Ioc a (a+k.succ) = insert (a+k+1) (Ioc a (a+k)) := by
      ext i
      simp only [mem_Ioc,mem_insert]
      omega
    rw [hs,prod_insert (by simp),lg_mul (det_ne (by omega)) hx]
    unfold tri at h ⊢
    push_cast at hd ⊢
    constructor <;> linarith


theorem cast_pos (k : ℕ) : (ff k : ℚ) ≠ 0 := by exact_mod_cast (ff_pos k).ne'

/-- This estimates the size of each coefficient, without making an assumption about cancellation. -/
theorem lg_weight {n k : ℕ} (hk : k ≤ 7*n) :
    lg (weight n k) ≤ 193/4 * (n:ℝ)^2 + 21*n := by
  have a := (lg_ff (14*n-k)).2
  have b := (lg_ff (7*n)).2
  have c := (lg_ff (6*n)).1
  have d := (lg_ff (8*n-k)).1
  have e := (lg_ff k).1
  have f := (lg_ff (7*n-k)).1
  rw [← lg_abs, weight_abs hk, top, bot]
  simp only [Nat.cast_mul]
  rw [lg_div (mul_ne_zero (cast_pos _) (cast_pos _))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (cast_pos _) (cast_pos _)) (cast_pos _)) (cast_pos _)),
    lg_mul (cast_pos _) (cast_pos _),
    lg_mul (mul_ne_zero (mul_ne_zero (cast_pos _) (cast_pos _)) (cast_pos _)) (cast_pos _),
    lg_mul (mul_ne_zero (cast_pos _) (cast_pos _)) (cast_pos _),
    lg_mul (cast_pos _) (cast_pos _)]
  rw [Nat.cast_sub (show k ≤ 14*n by omega)] at a
  rw [Nat.cast_sub (show k ≤ 8*n by omega)] at d
  rw [Nat.cast_sub hk] at f
  unfold tri at a b c d e f
  push_cast at a b c d e f
  linarith only [a,b,c,d,e,f, sq_nonneg ((k:ℝ) - n/2), Nat.cast_nonneg (α := ℝ) k]

def kernel (n m : ℕ) : ℚ := ∑ k ∈ range (7*n+1), weight n k / F (m-k)

/-- All factors in the determinant formula have positive index on this tail. -/
theorem lg_kernel {n : ℕ} (hn : 4 ∣ n) (t : ℕ) :
    let x := lg (kernel n (14*n+1+t));
    -49 * (n:ℝ)^2 - 27*n - (n+1)*(t:ℝ) ≤ x ∧
    x ≤ -49 * (n:ℝ)^2 - n + 1 - (n+1)*(t:ℝ) := by
  let m := 14*n+1+t
  have hm : 14*n < m := by unfold m; omega
  have he : ((-1:ℚ)^m)^(n/2) = 1 := by
    obtain ⟨j,rfl⟩ := hn
    rw [show 4*j/2 = 2*j by omega, ← pow_mul, ← mul_assoc, mul_comm m 2, mul_assoc,
        pow_mul, show (-1:ℚ)^2 = 1 by norm_num, one_pow]
  have h1 := lg_ff (7*n)
  have h2 := lg_ff (6*n)
  have h3 := lg_int_det m (8*n) (6*n) (by omega)
  have h4 := lg_range_det m (7*n+1) (by omega)
  rw [show 8*n+6*n = 14*n by omega] at h3
  have hi : (∏ i ∈ Ioc (8*n) (14*n), det i m) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i h => det_ne (by have := (mem_Ioc.mp h).2; omega)
  have hr : (∏ i ∈ range (7*n+1), det i m) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i h => det_ne (by have := mem_range.mp h; omega)
  dsimp only
  rw [kernel, weight_sum (by omega) (show 8*n < m by omega), hom, he, one_mul,
      lg_mul (div_ne_zero (cast_pos _) (cast_pos _)) (div_ne_zero hi hr),
      lg_div (cast_pos _) (cast_pos _), lg_div hi hr]
  unfold tri at h1 h2 h3 h4
  unfold m at h3 h4 ⊢
  push_cast at h1 h2 h3 h4
  constructor <;> linarith only [h1,h2,h3,h4]

end MeasureScout
