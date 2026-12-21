module

public import ThinInvariant
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section

open Polynomial

namespace Thin

variable {K : Type*} [Field K]

/-- The irrationality hypothesis and a nonzero row of frame contractions
ensure neither embedded error vanishes. -/
theorem embedded_error_ne_zero (σ : K →+* ℝ) {ξ : ℝ}
    (hξ : ξ ∉ Set.range σ) {q p : K} (hqp : q ≠ 0 ∨ p ≠ 0) :
    σ q * ξ - σ p ≠ 0 := by
  intro h
  have hh := sub_eq_zero.mp h
  by_cases hq : q = 0
  · have hp : p ≠ 0 := hqp.resolve_left (fun hn => hn hq)
    apply hp
    apply σ.injective
    simpa [hq] using hh.symm
  · apply hξ
    refine ⟨p / q, ?_⟩
    rw [map_div₀]
    exact (div_eq_iff ((map_ne_zero σ).mpr hq)).mpr (by rw [mul_comm]; exact hh.symm)

/-- A fixed positive denominator and an integral nonzero norm give
a uniform log lower bound on evaluated multipliers. -/
theorem log_pair_lower_of_integral_norm (σ₀ σ₁ : K →+* ℝ)
    {D : ℕ} (hD : 0 < D) {a : K} (ha : a ≠ 0)
    (hint : ∃ z : ℤ, σ₀ ((D : K) * a) * σ₁ ((D : K) * a) = z) :
    -2 * Real.log D ≤ Real.log (|σ₀ a| * |σ₁ a|) := by
  obtain ⟨z, hz⟩ := hint
  have h₀ : σ₀ a ≠ 0 := (map_ne_zero σ₀).mpr ha
  have h₁ : σ₁ a ≠ 0 := (map_ne_zero σ₁).mpr ha
  have hDr : 0 < (D : ℝ) := by exact_mod_cast hD
  have hz' : (D : ℝ) ^ 2 * (σ₀ a * σ₁ a) = (z : ℝ) := by
    simp only [map_mul, map_natCast] at hz
    linarith only [hz]
  have hza : (D : ℝ) ^ 2 * (|σ₀ a| * |σ₁ a|) = |(z : ℝ)| := by
    have hh := congrArg abs hz'
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (D : ℝ))] at hh
    exact hh
  have hza_pos : 0 < |(z : ℝ)| := by rw [← hza]; positivity
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at hza_pos
  have hz1 : 1 ≤ |(z : ℝ)| := by
    rw [← Int.cast_abs, ← Int.cast_one (R := ℝ)]
    exact_mod_cast (show (1 : ℤ) ≤ |z| by have := abs_pos.mpr hz0; omega)
  have hlog := Real.log_nonneg hz1
  rw [← hza, Real.log_mul (pow_ne_zero _ hDr.ne') (mul_ne_zero (abs_ne_zero.mpr h₀)
    (abs_ne_zero.mpr h₁)), Real.log_pow] at hlog
  norm_num at hlog
  linarith

/-- Field/embedding form of the cumulative transfer contradiction. The
functions `e₀,e₁` are the contractions with the embedded error columns.
The signed field identity is used at both embeddings before taking products. -/
theorem no_invariant_multiplier (σ₀ σ₁ : K →+* ℝ)
    (e₀ e₁ : ℕ → ℝ) (h : ℕ → K) (lambda : K[X]) (x : ℕ → K)
    (D : ℕ) (hD : 0 < D) (H H₀ B B₀ B₁ : ℝ)
    (he₀ : ∀ n, e₀ n ≠ 0) (he₁ : ∀ n, e₁ n ≠ 0)
    (hh : ∀ n, h n ≠ 0)
    (hrec₀ : ∀ n, σ₀ (h n) * e₀ (n + 1) = σ₀ (lambda.eval (x n)) * e₀ n)
    (hrec₁ : ∀ n, σ₁ (h n) * e₁ (n + 1) = σ₁ (lambda.eval (x n)) * e₁ n)
    (hint : ∀ n, ∃ z : ℤ, σ₀ ((D : K) * lambda.eval (x n)) *
      σ₁ ((D : K) * lambda.eval (x n)) = z)
    (hlog : ∀ n, Real.log (|σ₀ (h n)| * |σ₁ (h n)|) ≤ H * n + H₀)
    (elog : ∀ n, Real.log (|e₀ n| * |e₁ n|) ≤ -B * (n : ℝ) ^ 2 + B₀ * n + B₁)
    (hgap : H < 2 * B) : False := by
  have hl (n : ℕ) : lambda.eval (x n) ≠ 0 := by
    intro hl0
    have hr := hrec₀ n
    simp only [hl0, map_zero, zero_mul, mul_eq_zero] at hr
    exact hr.elim ((map_ne_zero σ₀).mpr (hh n)) (he₀ (n + 1))
  refine no_quadratic_decay_of_transfer (fun n => |e₀ n| * |e₁ n|)
    (fun n => |σ₀ (h n)| * |σ₁ (h n)|)
    (fun n => |σ₀ (lambda.eval (x n))| * |σ₁ (lambda.eval (x n))|)
    H H₀ (2 * Real.log D) B B₀ B₁ ?_ ?_ ?_ ?_ hlog ?_ elog hgap
  · exact fun n => mul_pos (abs_pos.mpr (he₀ n)) (abs_pos.mpr (he₁ n))
  · exact fun n => mul_pos (abs_pos.mpr ((map_ne_zero σ₀).mpr (hh n)))
      (abs_pos.mpr ((map_ne_zero σ₁).mpr (hh n)))
  · exact fun n => mul_pos (abs_pos.mpr ((map_ne_zero σ₀).mpr (hl n)))
      (abs_pos.mpr ((map_ne_zero σ₁).mpr (hl n)))
  · intro n
    have hz₀ := congrArg abs (hrec₀ n)
    have hz₁ := congrArg abs (hrec₁ n)
    simp only [abs_mul] at hz₀ hz₁
    calc
      _ = (|σ₀ (h n)| * |e₀ (n + 1)|) * (|σ₁ (h n)| * |e₁ (n + 1)|) := by ring
      _ = _ := by rw [hz₀, hz₁]; ring
  · intro n
    have hlog' := log_pair_lower_of_integral_norm σ₀ σ₁ hD (hl n) (hint n)
    linarith

end Thin
