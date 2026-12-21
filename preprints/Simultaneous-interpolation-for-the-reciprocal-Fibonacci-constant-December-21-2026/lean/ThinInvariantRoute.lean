module

public import ThinPrimitive
public import ThinInvariantField

@[expose] public section

open Polynomial

namespace Thin

variable {K : Type*} [Field K]

def rowDot {R : Type*} [CommSemiring R] (A B : R × R) : R :=
  A.1 * B.1 + A.2 * B.2

noncomputable def rowEval (a : K) (A : K[X] × K[X]) : K × K :=
  (A.1.eval a, A.2.eval a)

noncomputable def transferColumn (t₀₀ t₀₁ t₁₀ t₁₁ : K[X]) (a : K) (Q : K × K) : K × K :=
  (t₀₀.eval a * Q.1 + t₀₁.eval a * Q.2, t₁₀.eval a * Q.1 + t₁₁.eval a * Q.2)

theorem rowDot_transfer (c a : K) (t₀₀ t₀₁ t₁₀ t₁₁ : K[X])
    (A : K[X] × K[X]) (Q : K × K) :
    rowDot (rowEval a (transferRow c t₀₀ t₀₁ t₁₀ t₁₁ A)) Q =
      rowDot (rowEval (c * a) A) (transferColumn t₀₀ t₀₁ t₁₀ t₁₁ a Q) := by
  simp only [rowDot, rowEval, transferRow, transferColumn,
    eval_add, eval_mul, eval_comp, eval_C, eval_X]
  ring

theorem rowDot_mul_eval {A : K[X] × K[X]} (a : K) (Q : K × K) (f : K[X]) :
    rowDot (rowEval a (rowScale f A)) Q = f.eval a * rowDot (rowEval a A) Q := by
  simp only [rowDot, rowEval, rowScale, eval_mul]
  ring

theorem rowDot_mul_column (A Q : K × K) (h : K) :
    rowDot A (rowScale h Q) = h * rowDot A Q := by
  simp only [rowDot, rowScale]
  ring

theorem eval_primitive_row (a : K) {A : K[X] × K[X]}
    (hA : IsCoprime A.1 A.2) : rowEval a A ≠ 0 := by
  obtain ⟨s, t, h⟩ := hA
  intro hz
  have h₁ : A.1.eval a = 0 := congrArg Prod.fst hz
  have h₂ : A.2.eval a = 0 := congrArg Prod.snd hz
  have he := congrArg (Polynomial.eval a) h
  simp [h₁, h₂] at he

theorem frame_contractions_ne_zero {A Q P : K × K} (hA : A ≠ 0)
    (hQP : rowDet Q P ≠ 0) : rowDot A Q ≠ 0 ∨ rowDot A P ≠ 0 := by
  by_contra! h
  obtain ⟨hq, hp⟩ := h
  have h1 : A.1 * rowDet Q P = 0 := by
    unfold rowDet rowDot at *
    linear_combination P.2 * hq - Q.2 * hp
  have h2 : A.2 * rowDet Q P = 0 := by
    unfold rowDet rowDot at *
    linear_combination Q.1 * hp - P.1 * hq
  exact hA (Prod.ext ((mul_eq_zero.mp h1).resolve_right hQP)
    ((mul_eq_zero.mp h2).resolve_right hQP))

noncomputable def frameError (σ : K →+* ℝ) (ξ : ℝ)
    (a : K) (A : K[X] × K[X]) (Q P : K × K) : ℝ :=
  σ (rowDot (rowEval a A) Q) * ξ - σ (rowDot (rowEval a A) P)

/-- Abstract invariant-row exclusion for a polynomial normalization of
a two-row transfer. The transfer and analytical growth bounds appear as
separate inputs and can be checked against a specific frame. -/
theorem shifted_det_ne_zero
    (c : K) (hc : c ≠ 0) (t₀₀ t₀₁ t₁₀ t₁₁ : K[X])
    (σ₀ σ₁ : K →+* ℝ) (ξ : ℝ)
    (hξ₀ : ξ ∉ Set.range σ₀) (hξ₁ : ξ ∉ Set.range σ₁)
    (x h : ℕ → K) (Q P : ℕ → K × K)
    (hx : ∀ n, x (n + 1) = c * x n)
    (hh : ∀ n, h n ≠ 0) (hFrame : ∀ n, rowDet (Q n) (P n) ≠ 0)
    (hQ : ∀ n, transferColumn t₀₀ t₀₁ t₁₀ t₁₁ (x n) (Q n) =
      rowScale (h n) (Q (n + 1)))
    (hP : ∀ n, transferColumn t₀₀ t₀₁ t₁₀ t₁₁ (x n) (P n) =
      rowScale (h n) (P (n + 1)))
    (hint : ∀ f : K[X], ∃ D : ℕ, 0 < D ∧ ∀ n, ∃ z : ℤ,
      σ₀ ((D : K) * f.eval (x n)) * σ₁ ((D : K) * f.eval (x n)) = z)
    (H H₀ B : ℝ) (hgap : H < 2 * B)
    (hlog : ∀ n, Real.log (|σ₀ (h n)| * |σ₁ (h n)|) ≤ H * n + H₀)
    (elog : ∀ A : K[X] × K[X], IsCoprime A.1 A.2 → ∃ B₀ B₁ : ℝ, ∀ n,
      Real.log (|frameError σ₀ ξ (x n) A (Q n) (P n)| *
        |frameError σ₁ ξ (x n) A (Q n) (P n)|) ≤ -B * (n : ℝ) ^ 2 + B₀ * n + B₁)
    {A : K[X] × K[X]} (hA : A ≠ 0) :
    rowDet A (transferRow c t₀₀ t₀₁ t₁₀ t₁₁ A) ≠ 0 := by
  intro hdet
  obtain ⟨A', hA', lambda, hmul⟩ :=
    primitive_of_invariant c hc t₀₀ t₀₁ t₁₀ t₁₁ hA hdet
  obtain ⟨D, hD, hnorm⟩ := hint lambda
  obtain ⟨B₀, B₁, hE⟩ := elog A' hA'
  have hne (σ : K →+* ℝ) (hξ : ξ ∉ Set.range σ) (n : ℕ) :
      frameError σ ξ (x n) A' (Q n) (P n) ≠ 0 :=
    embedded_error_ne_zero σ hξ (frame_contractions_ne_zero (eval_primitive_row (x n) hA') (hFrame n))
  have step (S : ℕ → K × K)
      (hS : ∀ n, transferColumn t₀₀ t₀₁ t₁₀ t₁₁ (x n) (S n) =
        rowScale (h n) (S (n + 1))) (n : ℕ) :
      h n * rowDot (rowEval (x (n + 1)) A') (S (n + 1)) =
        lambda.eval (x n) * rowDot (rowEval (x n) A') (S n) := by
    have ht := rowDot_transfer c (x n) t₀₀ t₀₁ t₁₀ t₁₁ A' (S n)
    rw [hmul, rowDot_mul_eval, hS n, ← hx n, rowDot_mul_column] at ht
    exact ht.symm
  have hrec (σ : K →+* ℝ) (n : ℕ) :
      σ (h n) * frameError σ ξ (x (n + 1)) A' (Q (n + 1)) (P (n + 1)) =
        σ (lambda.eval (x n)) * frameError σ ξ (x n) A' (Q n) (P n) := by
    have hq := congrArg σ (step Q hQ n)
    have hp := congrArg σ (step P hP n)
    simp only [map_mul] at hq hp
    unfold frameError
    linear_combination ξ * hq - hp
  exact no_invariant_multiplier σ₀ σ₁ (fun n => frameError σ₀ ξ (x n) A' (Q n) (P n))
    (fun n => frameError σ₁ ξ (x n) A' (Q n) (P n)) h lambda x D hD H H₀ B B₀ B₁
    (hne σ₀ hξ₀) (hne σ₁ hξ₁) hh (hrec σ₀) (hrec σ₁) hnorm hlog hE hgap

end Thin
