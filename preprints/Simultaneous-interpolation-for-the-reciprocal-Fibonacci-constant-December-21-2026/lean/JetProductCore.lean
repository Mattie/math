module

public import JetIterate
public import Mathlib.Analysis.Normed.Ring.Lemmas

@[expose] public section

open scoped BigOperators

namespace Thin

variable {F E : Type*} [NormedField F] [NormedAddCommGroup E] [NormedSpace F E]

theorem jetIterate_congr_steps {T S : ℕ → E →ₗ[F] E} {i n : ℕ}
    (h : ∀ j, i ≤ j → j < i+n → T j = S j) :
    jetIterate T i n = jetIterate S i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    change (jetIterate T (i+1) n).comp (T i) = (jetIterate S (i+1) n).comp (S i)
    rw [h i le_rfl (by omega)]
    have hh := ih (i := i+1) (fun j hj hj' => h j (by omega) (by omega))
    rw [hh]

theorem jetIterate_quadratic_prefix (ι : ℝ →+* F) (hι : ∀ r : ℝ, ‖ι r‖ = |r|)
    (T : ℕ → E →ₗ[F] E) (u e : ℕ → E) (α : ℕ → F)
    (A B C M s : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hM : 1 ≤ M)
    (n : ℕ) (hT : ∀ i < n, ∀ v, ‖T i v‖ ≤ M*‖v‖)
    (hRec : ∀ i < n, T i (u i) = α i • u (i+1)+e i)
    (hα : ∀ i < n, ‖α i‖ ≤ M*Real.exp (-A*(s-2*i)))
    (he : ∀ i < n, ‖e i‖ ≤ B*Real.exp (-A*(s-2*i)^2/4+C*(s-2*i))) :
    ‖jetIterate T 0 n (u 0)‖ ≤
      (2*M)^n * max (Real.exp (A*(s-2*n)^2/4)*‖u n‖) (B*Real.exp (C*s)) *
        Real.exp (-A*s^2/4) := by
  let T' (i : ℕ) := if i < n then T i else 0
  have hT' (i : ℕ) (v : E) : ‖T' i v‖ ≤ M*‖v‖ := by
    by_cases hi : i < n
    · simpa only [T', ite_eq_left hi] using hT i hi v
    · simp only [T', ite_eq_right hi, LinearMap.zero_apply, norm_zero]
      exact mul_nonneg (zero_le_one.trans hM) (norm_nonneg _)
  have hRec' (i : ℕ) (hi : i < n) : T' i (u i) = α i • u (i+1)+e i := by
    simpa only [T', ite_eq_left hi] using hRec i hi
  have hEq : jetIterate T' 0 n = jetIterate T 0 n := by
    apply jetIterate_congr_steps
    intro j _ hj
    simp only [zero_add] at hj
    simp only [T', ite_eq_left hj]
  rw [← hEq]
  exact jetIterate_quadratic ι hι T' u e α A B C M s hA hB hC hM hT' n hRec' hα he

/-- Independent scalar normalizations of the transfer factors multiply
to one scalar on the final row. -/
theorem jetIterate_scaled (T : ℕ → E →ₗ[F] E) (g : ℕ → F) (i n : ℕ) (v : E) :
    jetIterate (fun j => g j • T j) i n v =
      (∏ j ∈ Finset.range n, g (i+j)) • jetIterate T i n v := by
  induction n generalizing i v with
  | zero => simp [jetIterate]
  | succ n ih =>
    change jetIterate (fun j => g j • T j) (i+1) n ((g i • T i) v) = _
    rw [ih, LinearMap.smul_apply, map_smul, smul_smul, Finset.prod_range_succ']
    simp only [Nat.add_zero, jetIterate, LinearMap.comp_apply, Nat.add_assoc]
    congr 2
    apply Finset.prod_congr rfl
    intro j _
    congr 1
    omega

private theorem jet_log_radius_sum (s : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (s-2*(i : ℝ))) =
      (n : ℝ)*s-(n : ℝ)*((n : ℝ)-1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

theorem jet_normalization_prod_bound (g : ℕ → F) {c s : ℝ} (hc : 0 ≤ c)
    (n : ℕ) (h : ∀ i < n, ‖g i‖ ≤ Real.exp (c*(s-2*i))) :
    ‖∏ i ∈ Finset.range n, g i‖ ≤ Real.exp (c*(s^2/4+n)) := by
  rw [norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i hi => h i (Finset.mem_range.mp hi))).trans ?_
  rw [← Real.exp_sum, ← Finset.mul_sum, jet_log_radius_sum]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hc
  nlinarith only [sq_nonneg ((n : ℝ)-s/2)]

end Thin
