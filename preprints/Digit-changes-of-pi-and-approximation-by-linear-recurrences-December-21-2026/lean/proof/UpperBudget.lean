import UpperTranslation

open scoped BigOperators
open OAI.PiExponent OAI.PiExponent.Collision OAI.PiExponent.RowTranslation

namespace PiClose

noncomputable def transverseWeight {m : ℕ} (w : Fin m → ℝ) (g : Fin m →₀ ℕ) : ℝ :=
  ∑ i, w i * (g i : ℝ)

theorem norm_periodScalar_le {m : ℕ} (r : Fin m → ℂ) (j : ℕ)
    (β γ : Fin m →₀ ℕ) (w x : Fin m → ℝ) {B xmin E : ℝ}
    (hxmin : 0 < xmin) (hx : ∀ i, xmin ≤ x i)
    (hB : transverseWeight x γ ≤ B) (hE : Real.log 2 ≤ E)
    (herr : ∀ i, ‖(j : ℂ) * (r i - periodDirection)‖ ≤
      Real.exp (E - Real.log 2 - w i)) :
    ‖periodScalar r j β γ‖ ≤
      Real.exp (transverseWeight w β - transverseWeight w γ + E * (B / xmin)) := by
  unfold periodScalar
  rw [shiftCoefficient_eq]
  by_cases hβ : ∀ i, β i ≤ γ i
  · rw [norm_prod]
    have hd (i : Fin m) : ‖((γ i).choose (β i) : ℂ) *
        ((j : ℂ) * (r i - periodDirection)) ^ (γ i - β i)‖ ≤
        Real.exp ((γ i : ℝ) * E - w i * ((γ i : ℝ) - β i)) := by
      rw [norm_mul, norm_pow, Complex.norm_natCast]
      calc
        _ ≤ (2 : ℝ) ^ γ i * Real.exp (E - Real.log 2 - w i) ^ (γ i - β i) := by
          apply mul_le_mul _ (pow_le_pow_left₀ (norm_nonneg _) (herr i) _)
            (pow_nonneg (norm_nonneg _) _) (by positivity)
          exact_mod_cast Nat.choose_le_two_pow (γ i) (β i)
        _ = Real.exp ((γ i : ℝ) * Real.log 2 + ((γ i : ℝ) - β i) *
            (E - Real.log 2 - w i)) := by
          rw [Real.exp_add, Real.exp_nat_mul (Real.log 2), Real.exp_log (by norm_num),
            ← Nat.cast_sub (hβ i), Real.exp_nat_mul]
        _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          have hmul := mul_nonneg (Nat.cast_nonneg (β i) : (0 : ℝ) ≤ β i) (sub_nonneg.mpr hE)
          nlinarith
    apply (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hd i)).trans
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have hb := MatrixTranslationBounds.sum_exponents_le x (fun i => γ i) B xmin hxmin hx hB
    push_cast at hb
    simp only [transverseWeight, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    linarith [mul_le_mul_of_nonneg_right hb ((Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)).trans hE)]
  · push Not at hβ
    obtain ⟨i, hi⟩ := hβ
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    · simpa using Real.exp_nonneg
        (transverseWeight w β - transverseWeight w γ + E * (B / xmin))
    · simp [Nat.choose_eq_zero_of_lt hi]

theorem square_deficit_bound
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (group : ι → κ) (w : κ → ℝ) {A c : ℝ} (hc : 0 < c) :
    -(∑ i, w (group i)) -
      c * (∑ a, (multiplicity Finset.univ group a : ℝ) ^ 2) ≤
      -A * Fintype.card ι + ∑ a, (max (A - w a) 0) ^ 2 / (4 * c) := by
  classical
  let N : κ → ℝ := fun a => multiplicity Finset.univ group a
  have hN : ∀ a, 0 ≤ N a := fun _ => Nat.cast_nonneg _
  have hsum : (∑ a, N a) = Fintype.card ι := by
    dsimp [N]
    exact_mod_cast sum_multiplicity_univ group
  have hwsum : (∑ a, w a * N a) = ∑ i, w (group i) := by
    simp only [N, Collision.multiplicity]
    rw [← Finset.sum_fiberwise Finset.univ group (fun i => w (group i))]
    apply Finset.sum_congr rfl
    intro a ha
    have he : ∀ i ∈ Finset.univ.filter (fun i => group i = a), w (group i) = w a := by
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl he]
    simp [mul_comm]
  change -(∑ i, w (group i)) - c * (∑ a, (N a) ^ 2) ≤ _
  rw [← hwsum, ← hsum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a ha
  have h1 := mul_le_mul_of_nonneg_right (le_max_left (A - w a) 0) (hN a)
  have h2 := sq_nonneg (2 * c * N a - max (A - w a) 0)
  have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * c)
  have hpoint : (A - w a) * N a - c * N a ^ 2 ≤
      max (A - w a) 0 ^ 2 / (4 * c) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * c)).2
    nlinarith only [h2, h3]
  linarith only [hpoint]

end PiClose


