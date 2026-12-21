module

public import ThinInvariantRoute
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

open Polynomial
open scoped BigOperators

namespace Thin

variable {K : Type*} [Field K]

noncomputable def coeffAbs (σ : K →+* ℝ) (p : K[X]) : ℝ :=
  ∑ i ∈ Finset.range (p.natDegree + 1), |σ (p.coeff i)|

private theorem coeffAbs_nonneg (σ : K →+* ℝ) (p : K[X]) : 0 ≤ coeffAbs σ p :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

private theorem abs_eval_le_exp (σ : K →+* ℝ) (p : K[X]) (x : K) {u : ℝ}
    (hu : 0 ≤ u) (hx : |σ x| ≤ Real.exp u) :
    |σ (p.eval x)| ≤ coeffAbs σ p * Real.exp (p.natDegree * u) := by
  rw [← eval₂_at_apply, eval₂_eq_sum_range, coeffAbs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [abs_mul, abs_pow]
  have hpow : |σ x| ^ i ≤ Real.exp ((p.natDegree : ℝ) * u) := by
    calc
      _ ≤ Real.exp u ^ i := pow_le_pow_left₀ (abs_nonneg _) hx _
      _ = Real.exp ((i : ℝ) * u) := (Real.exp_natCast_mul i u).symm
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hu)
  exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)

theorem abs_frameError_le (σ : K →+* ℝ) (ξ : ℝ) (A : K[X] × K[X])
    (x : K) (Q P : K × K) {u v : ℝ} (hu : 0 ≤ u) (hx : |σ x| ≤ Real.exp u)
    (hE₁ : |σ Q.1 * ξ - σ P.1| ≤ Real.exp v)
    (hE₂ : |σ Q.2 * ξ - σ P.2| ≤ Real.exp v) :
    |frameError σ ξ x A Q P| ≤
      (coeffAbs σ A.1 + coeffAbs σ A.2) *
        Real.exp ((max A.1.natDegree A.2.natDegree : ℕ) * u + v) := by
  let d : ℝ := (max A.1.natDegree A.2.natDegree : ℕ)
  have h₁ : |σ (A.1.eval x)| ≤ coeffAbs σ A.1 * Real.exp (d * u) :=
    (abs_eval_le_exp σ A.1 x hu hx).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by dsimp [d]; exact_mod_cast (le_max_left A.1.natDegree A.2.natDegree)) hu))
        (coeffAbs_nonneg σ A.1))
  have h₂ : |σ (A.2.eval x)| ≤ coeffAbs σ A.2 * Real.exp (d * u) :=
    (abs_eval_le_exp σ A.2 x hu hx).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by dsimp [d]; exact_mod_cast (le_max_right A.1.natDegree A.2.natDegree)) hu))
        (coeffAbs_nonneg σ A.2))
  have hsum :
      frameError σ ξ x A Q P =
        σ (A.1.eval x) * (σ Q.1 * ξ - σ P.1) +
        σ (A.2.eval x) * (σ Q.2 * ξ - σ P.2) := by
    simp only [frameError, rowDot, rowEval, map_add, map_mul]
    ring
  rw [hsum, Real.exp_add]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul]
  calc
    _ ≤ (coeffAbs σ A.1 * Real.exp (d * u)) * Real.exp v +
        (coeffAbs σ A.2 * Real.exp (d * u)) * Real.exp v :=
      add_le_add (mul_le_mul h₁ hE₁ (abs_nonneg _) (mul_nonneg (coeffAbs_nonneg σ A.1) (Real.exp_pos _).le))
        (mul_le_mul h₂ hE₂ (abs_nonneg _) (mul_nonneg (coeffAbs_nonneg σ A.2) (Real.exp_pos _).le))
    _ = _ := by dsimp [d]; ring

/-- Contraction against a fixed polynomial row changes only the affine
part of the paired log-error bound. -/
theorem frameError_log_rate (σ₀ σ₁ : K →+* ℝ) (ξ : ℝ) (A : K[X] × K[X])
    (x : ℕ → K) (Q P : ℕ → K × K) (a a₀ B C C₀ : ℝ)
    (ha : 0 ≤ a) (ha₀ : 0 ≤ a₀)
    (hx₀ : ∀ n, |σ₀ (x n)| ≤ Real.exp (a * n + a₀))
    (hx₁ : ∀ n, |σ₁ (x n)| ≤ Real.exp (a * n + a₀))
    (hraw : ∀ n (σ : K →+* ℝ), σ = σ₀ ∨ σ = σ₁ →
      |σ (Q n).1 * ξ - σ (P n).1| ≤ Real.exp (-(B/2) * (n : ℝ)^2 + C * n + C₀) ∧
      |σ (Q n).2 * ξ - σ (P n).2| ≤ Real.exp (-(B/2) * (n : ℝ)^2 + C * n + C₀))
    (hne₀ : ∀ n, frameError σ₀ ξ (x n) A (Q n) (P n) ≠ 0)
    (hne₁ : ∀ n, frameError σ₁ ξ (x n) A (Q n) (P n) ≠ 0) :
    ∃ B₀ B₁ : ℝ, ∀ n,
      Real.log (|frameError σ₀ ξ (x n) A (Q n) (P n)| *
        |frameError σ₁ ξ (x n) A (Q n) (P n)|) ≤ -B * (n : ℝ) ^ 2 + B₀ * n + B₁ := by
  let d : ℝ := (max A.1.natDegree A.2.natDegree : ℕ)
  let t₀ := coeffAbs σ₀ A.1 + coeffAbs σ₀ A.2 + 1
  let t₁ := coeffAbs σ₁ A.1 + coeffAbs σ₁ A.2 + 1
  have ht₀ : 0 < t₀ := by dsimp [t₀]; linarith [coeffAbs_nonneg σ₀ A.1, coeffAbs_nonneg σ₀ A.2]
  have ht₁ : 0 < t₁ := by dsimp [t₁]; linarith [coeffAbs_nonneg σ₁ A.1, coeffAbs_nonneg σ₁ A.2]
  refine ⟨2 * (d * a + C), 2 * (d * a₀ + C₀) + Real.log (t₀ * t₁), fun n => ?_⟩
  let u := a * n + a₀
  let v := -(B/2) * (n : ℝ)^2 + C * n + C₀
  have hu : 0 ≤ u := by dsimp [u]; positivity
  obtain ⟨hr₁, hr₂⟩ := hraw n σ₀ (Or.inl rfl)
  obtain ⟨hr₃, hr₄⟩ := hraw n σ₁ (Or.inr rfl)
  have h₀ := abs_frameError_le σ₀ ξ A (x n) (Q n) (P n) hu (hx₀ n) hr₁ hr₂
  have h₁ := abs_frameError_le σ₁ ξ A (x n) (Q n) (P n) hu (hx₁ n) hr₃ hr₄
  have hpost₀ : |frameError σ₀ ξ (x n) A (Q n) (P n)| ≤ t₀ * Real.exp (d * u + v) :=
    h₀.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le)
  have hpost₁ : |frameError σ₁ ξ (x n) A (Q n) (P n)| ≤ t₁ * Real.exp (d * u + v) :=
    h₁.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le)
  have hpair := mul_le_mul hpost₀ hpost₁ (abs_nonneg _) (mul_nonneg ht₀.le (Real.exp_pos _).le)
  have hpos : 0 < |frameError σ₀ ξ (x n) A (Q n) (P n)| *
      |frameError σ₁ ξ (x n) A (Q n) (P n)| :=
    mul_pos (abs_pos.mpr (hne₀ n)) (abs_pos.mpr (hne₁ n))
  have hlog := Real.log_le_log hpos hpair
  rw [show (t₀ * Real.exp (d*u+v)) * (t₁ * Real.exp (d*u+v)) =
    (t₀*t₁) * Real.exp ((d*u+v)+(d*u+v)) by
      calc
        _ = (t₀ * t₁) * (Real.exp (d * u + v) * Real.exp (d * u + v)) := by ring
        _ = _ := by rw [← Real.exp_add],
    Real.log_mul (mul_ne_zero ht₀.ne' ht₁.ne') (Real.exp_ne_zero _), Real.log_exp] at hlog
  dsimp [u, v] at hlog
  linarith only [hlog]

end Thin
