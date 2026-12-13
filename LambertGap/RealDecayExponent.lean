module

public import LambertGap.UnequalCriterion
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-! The monomial exponent at the minimal real-axis selections. -/
namespace LambertGap

open Finset

def realDecayExponent {mR mC h : ℕ} (s : Fin (mC+h) → ℕ) (t : Fin (mR+h) → ℕ) : ℕ :=
  (∑ i, s (Fin.rev i)*(i.val+1)) + (∑ i, t (Fin.rev i)*(i.val+1)) +
    ∑ i : Fin h, (mC+i.val+1)*(mR+(Fin.rev i).val+1)

private theorem sum_quadratic_range (A B C : ℝ) (m : ℕ) :
    (∑ i ∈ range m, (A*(i : ℝ)^2+B*i+C)) =
      A*m*(m-1)*(2*m-1)/6 + B*m*(m-1)/2 + C*m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem sum_outer_exponent (m x : ℕ) :
    ((∑ i : Fin m, ((Fin.rev i).val+x)*(i.val+1) : ℕ) : ℝ) =
      (m : ℝ)^3/6 + (x : ℝ)*(m : ℝ)^2/2 + (x : ℝ)*m/2 - m/6 := by
  push_cast
  have hrev (i : Fin m) : ((Fin.rev i).val : ℝ) = m-1-i.val := by
    rw [Fin.val_rev]
    have hi : i.val < m := i.isLt
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    ring
  simp_rw [hrev]
  let A : ℝ := -1
  let B : ℝ := (m : ℝ)+x-2
  let C : ℝ := (m : ℝ)+x-1
  calc
    _ = ∑ i ∈ range m, (A*(i : ℝ)^2+B*i+C) := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply sum_congr rfl
      intro i _
      unfold A B C
      ring
    _ = _ := by rw [sum_quadratic_range]; unfold A B C; ring

private theorem sum_middle_exponent (mR mC h : ℕ) :
    ((∑ i : Fin h, (mC+i.val+1)*(mR+(Fin.rev i).val+1) : ℕ) : ℝ) =
      (h : ℝ)^3/6 + ((mR : ℝ)+(mC : ℝ)+1)*(h : ℝ)^2/2 +
        ((mR : ℝ)*mC+((mR : ℝ)+mC)/2+1/3)*h := by
  push_cast
  have hrev (i : Fin h) : ((Fin.rev i).val : ℝ) = h-1-i.val := by
    rw [Fin.val_rev]
    have hi : i.val < h := i.isLt
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    ring
  simp_rw [hrev]
  let A : ℝ := -1
  let B : ℝ := (mR : ℝ)+h-mC-1
  let C : ℝ := ((mR : ℝ)+h)*((mC : ℝ)+1)
  calc
    _ = ∑ i ∈ range h, (A*(i : ℝ)^2+B*i+C) := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply sum_congr rfl
      intro i _
      unfold A B C
      ring
    _ = _ := by rw [sum_quadratic_range]; unfold A B C; ring

theorem unequalRealDecayExponent_eq (n : ℕ) :
    (realDecayExponent (mR := 9*n) (mC := 8*n) (h := 160*n)
        (fun i => i.val+3*n) (fun j => j.val+5*n) : ℝ) =
      (1965199/3072000)*160^3*(n : ℝ)^3 + (29669/2)*(n : ℝ)^2 - (17/6)*n := by
  unfold realDecayExponent
  simp only [Nat.cast_add, sum_outer_exponent, sum_middle_exponent, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem unequalRealDecayExponent_ge (n : ℕ) :
    (1965199/3072000)*160^3*(n : ℝ)^3 ≤
      (realDecayExponent (mR := 9*n) (mC := 8*n) (h := 160*n)
        (fun i => i.val+3*n) (fun j => j.val+5*n) : ℝ) := by
  rw [unequalRealDecayExponent_eq]
  by_cases hn : n = 0
  · simp [hn]
  · have h : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith only [h, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr h)]

end LambertGap
