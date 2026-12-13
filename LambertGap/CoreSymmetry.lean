module

public import LambertGap.Determinant
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Symmetry of the finite Lambert kernel as a rational-function identity. -/

namespace LambertGap

open scoped BigOperators

variable {K : Type*} [Field K]

private theorem inv_pow_div_one_sub (x : K) (hx : x ≠ 0) (hden : 1 - x ≠ 0) (s : ℕ) :
    (x⁻¹)^s / (1 - x) = 1 / (1 - x) + ∑ i ∈ Finset.range s, (x⁻¹)^(i + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hstep : x⁻¹ / (1 - x) = 1 / (1 - x) + x⁻¹ := by
      field_simp [hx, hden]
      ring
    calc
      (x⁻¹)^(s + 1) / (1 - x) = (x⁻¹)^s * (x⁻¹ / (1 - x)) := by
        rw [pow_succ, mul_div_assoc]
      _ = (1 / (1 - x) + ∑ i ∈ Finset.range s, (x⁻¹)^(i + 1)) + (x⁻¹)^(s + 1) := by
        rw [hstep, mul_add, mul_one_div, ih, ← pow_succ]
      _ = _ := by rw [Finset.sum_range_succ, add_assoc]

private theorem coreEntry_normal_form (p Y : K) (hp : p ≠ 0)
    (hden : ∀ k : ℕ, 0 < k → 1 - p ^ k ≠ 0) (s t : ℕ) :
    coreEntry p Y s t = p^(s*t) *
      (Y + (∑ l ∈ Finset.range s, 1 / (1 - p^(l+1))) +
        (∑ l ∈ Finset.range t, 1 / (1 - p^(l+1))) +
        (∑ j ∈ Finset.range t, ∑ i ∈ Finset.range s, (p^((i+1)*(j+1)))⁻¹)) := by
  unfold coreEntry
  conv_rhs => rw [mul_add, mul_add, add_assoc]
  congr 1
  rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun j => p ^ (s * j) / (1 - p ^ (t - j)))]
  apply Finset.sum_congr rfl
  intro j hj
  have hjt := Finset.mem_range.mp hj
  have he : t - (t - 1 - j) = j + 1 := by omega
  have hmul : s * t = s * (t - 1 - j) + (j + 1) * s := by
    rw [Nat.mul_comm (j + 1), ← Nat.mul_add]
    congr 1
    omega
  have hpw : p ^ (s * (t - 1 - j)) = p ^ (s * t) * ((p ^ (j + 1))⁻¹)^s := by
    rw [hmul, pow_add, pow_mul p (j + 1), mul_assoc, ← mul_pow,
      mul_inv_cancel₀ (pow_ne_zero _ hp), one_pow, mul_one]
  rw [he, hpw, mul_div_assoc, inv_pow_div_one_sub (p ^ (j + 1)) (pow_ne_zero _ hp)
    (hden _ (Nat.succ_pos j)) s]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [inv_pow, ← pow_mul, Nat.mul_comm (j + 1)]

/-- The same finite core entry is obtained after exchanging its two indices. -/
theorem coreEntry_symm (p Y : K) (hp : p ≠ 0)
    (hden : ∀ k : ℕ, 0 < k → 1 - p ^ k ≠ 0) (s t : ℕ) :
    coreEntry p Y s t = coreEntry p Y t s := by
  rw [coreEntry_normal_form p Y hp hden s t, coreEntry_normal_form p Y hp hden t s, Nat.mul_comm t s]
  congr 1
  have h :
      (∑ j ∈ Finset.range t, ∑ i ∈ Finset.range s, (p^((i+1)*(j+1)))⁻¹) =
        ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range t, (p^((j+1)*(i+1)))⁻¹ := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.mul_comm (i + 1)]
  rw [h]
  ac_rfl

theorem borderedEntry_symm (p Y : K) (hp : p ≠ 0)
    (hden : ∀ k : ℕ, 0 < k → 1 - p ^ k ≠ 0) (s t : ℤ) :
    borderedEntry p Y s t = borderedEntry p Y t s := by
  by_cases hs : s < 0 <;> by_cases ht : t < 0 <;>
    simp [borderedEntry, hs, ht, Int.mul_comm, coreEntry_symm p Y hp hden]

end LambertGap
