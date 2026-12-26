import LowerFinite

namespace PiClose

open scoped BigOperators
open OAI.PiExponent

variable {ι : Type*} [Fintype ι] {m : ℕ}

theorem lower_log_denom_le (x : Fin m → ℝ) (T : Fin m → ℕ) (C : ℝ)
    (β α : ι → Fin m → ℕ) (hα : ∀ a, (∑ i, β i a) ≤ ∑ i, α i a)
    (hT : ∀ a, Real.log (lowerLCM T a) ≤ C * x a) :
    Real.log (lowerDenom (lowerLCM T) (lowerExponents β α)) ≤
      C * ((∑ i, lowerWeight x (α i)) - ∑ i, lowerWeight x (β i)) := by
  rw [lower_log_denom _ _ (lowerLCM_pos T)]
  have ht : (∑ a, (lowerExponents β α a : ℝ) * (C * x a)) =
      C * ((∑ i, lowerWeight x (α i)) - ∑ i, lowerWeight x (β i)) := by
    unfold lowerWeight
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset (Fin m)))]
    simp only [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    unfold lowerExponents
    rw [Nat.cast_sub (hα a), Nat.cast_sum, Nat.cast_sum]
    rw [sub_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [← ht]
  exact Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hT a) (Nat.cast_nonneg _))

theorem lower_log_denom_le_six (x v : Fin m → ℝ) (κ C : ℝ)
    (hκ : 0 < κ) (hv : ∀ a, 0 ≤ v a) (hC : ∀ a, 6 * v a / κ ≤ C * x a)
    (β α : ι → Fin m → ℕ) (hα : ∀ a, (∑ i, β i a) ≤ ∑ i, α i a) :
    Real.log (lowerDenom (lowerLCM (fun a => ⌈v a / κ⌉₊)) (lowerExponents β α)) ≤
      C * ((∑ i, lowerWeight x (α i)) - ∑ i, lowerWeight x (β i)) := by
  apply lower_log_denom_le x _ C β α hα
  intro a
  have hcut : ((⌈v a / κ⌉₊ - 1 : ℕ) : ℝ) ≤ v a / κ := by
    by_cases hz : ⌈v a / κ⌉₊ = 0
    · simp [hz, div_nonneg (hv a) hκ.le]
    · have h := Nat.ceil_lt_add_one (div_nonneg (hv a) hκ.le)
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hz), Nat.cast_one]
      linarith
  have hconst : Arithmetic.lcmConstant ≤ 6 := by
    unfold Arithmetic.lcmConstant
    have hlog := Real.log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num)
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  calc
    _ ≤ Arithmetic.lcmConstant * ((⌈v a / κ⌉₊ - 1 : ℕ) : ℝ) := Arithmetic.log_lcmUpto_le _
    _ ≤ 6 * ((⌈v a / κ⌉₊ - 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hconst (by positivity)
    _ ≤ 6 * v a / κ := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hcut (by norm_num)
    _ ≤ _ := hC a

end PiClose




