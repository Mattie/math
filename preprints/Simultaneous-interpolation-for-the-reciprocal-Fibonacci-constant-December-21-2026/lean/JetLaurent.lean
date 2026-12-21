module

public import JetProductCore

@[expose] public section

namespace Thin

variable {F E : Type*} [NormedField F] [NormedAddCommGroup E] [NormedSpace F E]

theorem jet_inverse_radius_pow_norm (q x : F) (κ s : ℝ) (i H : ℕ)
    (hq : ‖q‖ = Real.exp (2*κ)) (hx : ‖x‖ = Real.exp (-κ*s)) :
    ‖((q^i*x)⁻¹)^H‖ = Real.exp (((H : ℝ)*κ)*(s-2*i)) := by
  rw [norm_pow, norm_inv, norm_mul, norm_pow, hq, hx,
    ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_neg, ← Real.exp_natCast_mul]
  congr 1
  ring

/-- Restore the Laurent monomial at each factor. The quadratic term is
the sum of the descending log radii, and the explicit linear term
covers the endpoints of the product. -/
theorem jet_restore_laurent_bound
    (T : ℕ → E →ₗ[F] E) (q x : F) (κ s B : ℝ) (H n : ℕ) (u : E) (hκ : 0 ≤ κ)
    (hq : ‖q‖ = Real.exp (2*κ)) (hx : ‖x‖ = Real.exp (-κ*s))
    (h : ‖jetIterate T 0 n u‖ ≤ B) :
    ‖jetIterate (fun i => ((q^i*x)⁻¹)^H • T i) 0 n u‖ ≤
      B*Real.exp (((H : ℝ)*κ)*(s^2/4+n)) := by
  rw [jetIterate_scaled, norm_smul]
  simp only [zero_add]
  have hprod := jet_normalization_prod_bound
    (fun i => ((q^i*x)⁻¹)^H) (c := (H : ℝ)*κ) (s := s) (by positivity) n
      (fun i _ => (jet_inverse_radius_pow_norm q x κ s i H hq hx).le)
  rw [mul_comm B]
  exact mul_le_mul hprod h (norm_nonneg _) (Real.exp_pos _).le

end Thin
