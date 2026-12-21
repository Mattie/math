module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Thin

private theorem projective_denominator_lower {b d t δ : ℝ}
    (hb : |b| ≤ δ) (hd : 2*δ ≤ |d|) (ht : |t| ≤ 1) :
    δ ≤ |d-b*t| := by
  have hbt : |b*t| ≤ δ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg b) ht).trans hb
  have hh := abs_add_le (d-b*t) (b*t)
  rw [sub_add_cancel] at hh
  linarith only [hb, hd, hbt, hh]

/-- A projective transfer with small determinant determines at most one
bounded backward orbit. This argument uses the transport equations
directly, without choosing a sign or dividing by a frame entry. -/
theorem bounded_projective_orbit_unique
    (a b c d x y : ℕ → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hb : ∀ n, |b n| ≤ δ) (hd : ∀ n, 2*δ ≤ |d n|)
    (hdet : ∀ n, |a n*d n-b n*c n| ≤ δ^2/2)
    (hx : ∀ n, |x n| ≤ 1) (hy : ∀ n, |y n| ≤ 1)
    (hRx : ∀ n, c n+d n*x n = (a n+b n*x n)*x (n+1))
    (hRy : ∀ n, c n+d n*y n = (a n+b n*y n)*y (n+1)) :
    ∀ n, x n = y n := by
  have hstep (n : ℕ) :
      |x n-y n| ≤ (1/2 : ℝ)*|x (n+1)-y (n+1)| := by
    let z₀ := d n-b n*x (n+1)
    let z₁ := d n-b n*y (n+1)
    have heq : (x n-y n)*z₀*z₁ = (a n*d n-b n*c n)*(x (n+1)-y (n+1)) := by
      dsimp [z₀,z₁]
      linear_combination (d n-b n*y (n+1))*hRx n - (d n-b n*x (n+1))*hRy n
    have hxden : δ ≤ |z₀| := projective_denominator_lower (hb n) (hd n) (hx (n+1))
    have hyden : δ ≤ |z₁| := projective_denominator_lower (hb n) (hd n) (hy (n+1))
    have he := congrArg abs heq
    simp only [abs_mul] at he
    have hbound : |x n-y n| *δ^2 ≤ (δ^2/2)*|x (n+1)-y (n+1)| := by
      calc
        _ ≤ |x n-y n| *(|z₀| *|z₁|) := mul_le_mul_of_nonneg_left
          (by rw [pow_two]; exact mul_le_mul hxden hyden hδ.le (abs_nonneg _)) (abs_nonneg _)
        _ = |a n*d n-b n*c n| *|x (n+1)-y (n+1)| := by rw [← mul_assoc, he]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hdet n) (abs_nonneg _)
    by_contra! hh
    have hh' := mul_lt_mul_of_pos_right hh (sq_pos_of_pos hδ)
    linarith only [hh', hbound]
  have hiter (k : ℕ) : ∀ n, |x n-y n| ≤ (1/2 : ℝ)^k*2 := by
    induction k with
    | zero =>
      intro n
      have h : |x n-y n| ≤ |x n|+|y n| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (x n) (-(y n))
      have h'' := h.trans (add_le_add (hx n) (hy n))
      norm_num only [pow_zero, one_mul, one_add_one_eq_two] at h'' ⊢
      exact h''
    | succ k ih =>
      intro n
      calc
        _ ≤ (1/2 : ℝ)*|x (n+1)-y (n+1)| := hstep n
        _ ≤ (1/2 : ℝ)*((1/2 : ℝ)^k*2) :=
          mul_le_mul_of_nonneg_left (ih (n+1)) (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  intro n
  have hlim : Filter.Tendsto (fun k : ℕ => (1/2 : ℝ)^k*2) Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ))
        (by norm_num : (1/2 : ℝ) < 1)).mul_const (2 : ℝ)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
    (ge_of_tendsto hlim (Filter.Eventually.of_forall (fun k => hiter k n))) (abs_nonneg _)))

end Thin
