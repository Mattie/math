module

public import Winner
public import Moments
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Normed.Algebra.Exponential

@[expose] public section

/-!
# Evaluating the exponential polynomial

The weighted Hasse rows give the derivatives at zero. Dividing by the
factorials and summing on the open disk recovers the given exponential
polynomial. We prove convergence before using the series for the exponential.
-/

open Finset

namespace Expo.Expansion

variable {K : Type*} [NontriviallyNormedField K] [CharZero K]

private theorem shift (x z w : K) (h k : ℕ) :
    ((↑((k + h).choose h) * x ^ (k + h - h)) * w) / ((k + h).factorial : K) * z ^ (k + h) =
      w * z ^ h / (h.factorial : K) * ((x * z) ^ k / (k.factorial : K)) := by
  have hn (j : ℕ) : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  rw [Nat.add_sub_cancel, pow_add, mul_pow, div_mul_eq_mul_div, div_mul_div_comm,
    div_eq_div_iff (hn _) (mul_ne_zero (hn _) (hn _)),
    ← Nat.add_choose_mul_factorial_mul_factorial k h, Nat.cast_mul, Nat.cast_mul]
  ring

/-- Shifting by the polynomial degree accounts for both factorials. -/
private theorem hasSum_term (x z w : K) (h : ℕ)
    (hexp : HasSum (fun k : ℕ => (x * z) ^ k / (k.factorial : K)) (NormedSpace.exp (x * z))) :
    HasSum (fun j : ℕ => ((↑(j.choose h) * x ^ (j - h)) * w) / (j.factorial : K) * z ^ j)
      (w * z ^ h / (h.factorial : K) * NormedSpace.exp (x * z)) := by
  rw [← hasSum_nat_add_iff' h]
  have he : ∑ j ∈ range h, ((↑(j.choose h) * x ^ (j - h)) * w) / (j.factorial : K) * z ^ j = 0 := by
    refine sum_eq_zero fun j hj => ?_
    simp [Nat.choose_eq_zero_of_lt (mem_range.mp hj)]
  rw [he, sub_zero]
  simp_rw [shift]
  exact hexp.mul_left _

variable [CompleteSpace K] [IsUltrametricDist K] {p : ℕ} {ρ : ℝ}

/-- At an interior point the exponential series converges to Mathlib's exponential. -/
theorem hasSum_exp (hp : p.Prime) (hr : 0 < ρ) (hr1 : ρ < 1)
    (hrad : ρ ^ (p - 1) = ‖(p : K)‖) (z : K) (hz : ‖z‖ < ρ) :
    HasSum (fun j : ℕ => z ^ j / (j.factorial : K)) (NormedSpace.exp z) := by
  let a : ℕ → K := fun j => 1 / (j.factorial : K)
  have hb (j : ℕ) : ‖a j‖ * ρ ^ j ≤ 1 := by
    unfold a
    rw [Factorial.norm_div hp hr hr1 hrad, norm_one, mul_one]
    exact pow_le_one₀ hr.le hr1.le
  obtain ⟨r, hzr, hrρ⟩ := exists_between hz
  have hpos := (norm_nonneg z).trans_lt hzr
  have ht := BoundaryDominance.tendsto_of_bound hr hb r hpos hrρ
  have hs := Strassmann.summable_hasse hpos ht hzr.le 0
  rw [NormedSpace.exp_eq_tsum_div]
  apply Summable.hasSum
  simpa [a, div_eq_mul_inv, mul_comm] using hs

/-- The normalized Hasse rows sum to the exponential polynomial at every point
of the open disk. The weights may be arbitrary field elements. -/
theorem hasSum (hp : p.Prime) (hr : 0 < ρ) (hr1 : ρ < 1)
    (hrad : ρ ^ (p - 1) = ‖(p : K)‖) (U : Finset ℕ) (d : ℕ → ℕ)
    (x : ℕ → K) (w : ℕ → ℕ → K) (hx : ∀ i ∈ U, ‖x i‖ ≤ 1) (z : K) (hz : ‖z‖ < ρ) :
    HasSum (fun j : ℕ => Winner.series (Moments.hasseRow U d x w) j * z ^ j)
      (∑ i ∈ U, (∑ h ∈ range (d i), w h i * z ^ h / (h.factorial : K)) *
        NormedSpace.exp (x i * z)) := by
  simp only [Winner.series, Moments.hasseRow, smul_eq_mul, sum_div, sum_mul]
  apply hasSum_sum
  intro i hi
  have hi' : ‖x i * z‖ < ρ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z) (hx i hi)).trans_lt hz
  apply hasSum_sum
  intro h _
  exact hasSum_term (x i) z (w h i) h (hasSum_exp hp hr hr1 hrad _ hi')

/-- Pointwise form of the series identity on the open disk. -/
theorem eval (hp : p.Prime) (hr : 0 < ρ) (hr1 : ρ < 1)
    (hrad : ρ ^ (p - 1) = ‖(p : K)‖) (U : Finset ℕ) (d : ℕ → ℕ)
    (x : ℕ → K) (w : ℕ → ℕ → K) (hx : ∀ i ∈ U, ‖x i‖ ≤ 1) (z : K) (hz : ‖z‖ < ρ) :
    (∑' j : ℕ, Winner.series (Moments.hasseRow U d x w) j * z ^ j) =
      ∑ i ∈ U, (∑ h ∈ range (d i), w h i * z ^ h / (h.factorial : K)) *
        NormedSpace.exp (x i * z) :=
  (hasSum hp hr hr1 hrad U d x w hx z hz).tsum_eq

end Expo.Expansion
