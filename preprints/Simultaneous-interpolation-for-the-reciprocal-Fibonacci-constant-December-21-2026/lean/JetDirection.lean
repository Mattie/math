module

public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

namespace Thin

variable {K : Type*} [NormedField K]

/-- Right multiplication on rows by a two-by-two matrix. -/
def jetMatrixAction (a b c d : K) : (K × K) →ₗ[K] (K × K) where
  toFun p := (p.1*a+p.2*c, p.1*b+p.2*d)
  map_add' p q := by
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' r p := by
    apply Prod.ext <;> simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> ring

theorem jetMatrixAction_norm (a b c d : K) (M : ℝ)
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (hc : ‖c‖ ≤ M) (hd : ‖d‖ ≤ M)
    (p : K × K) : ‖jetMatrixAction a b c d p‖ ≤ 2*M*‖p‖ := by
  have hp₁ : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _
  have hp₂ : ‖p.2‖ ≤ ‖p‖ := le_max_right _ _
  change max ‖p.1*a+p.2*c‖ ‖p.1*b+p.2*d‖ ≤ _
  apply max_le
  · calc
      _ ≤ ‖p.1*a‖+‖p.2*c‖ := norm_add_le .. 
      _ ≤ ‖p‖*M+‖p‖*M := by
        simp only [norm_mul]
        exact add_le_add (mul_le_mul hp₁ ha (norm_nonneg _) (norm_nonneg p))
          (mul_le_mul hp₂ hc (norm_nonneg _) (norm_nonneg p))
      _ = _ := by ring
  · calc
      _ ≤ ‖p.1*b‖+‖p.2*d‖ := norm_add_le .. 
      _ ≤ ‖p‖*M+‖p‖*M := by
        simp only [norm_mul]
        exact add_le_add (mul_le_mul hp₁ hb (norm_nonneg _) (norm_nonneg p))
          (mul_le_mul hp₂ hd (norm_nonneg _) (norm_nonneg p))
      _ = _ := by ring

theorem reverse_jet_action (a b c d p p' : K) :
    jetMatrixAction d (-b) (-c) a (-p,1) =
      (a+b*p) • (-p',1) + (-(c+d*p-(a+b*p)*p'),0) := by
  apply Prod.ext <;> simp only [jetMatrixAction, LinearMap.coe_mk, AddHom.coe_mk,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

theorem forward_jet_action (a b c d p p' : K) :
    jetMatrixAction a b c d (1,-p) =
      (a-c*p) • (1,-p') + (0,-((-b)+d*p-(a-c*p)*p')) := by
  apply Prod.ext <;> simp only [jetMatrixAction, LinearMap.coe_mk, AddHom.coe_mk,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-- The determinant supplies the small transported scalar once the
projective denominator is bounded away from zero. -/
theorem jet_direction_scalar {a b c d p p' : K} {δ T B Z : ℝ}
    (hδ : 0 < δ) (hden : δ ≤ ‖d-b*p'‖)
    (hdet : ‖a*d-b*c‖ ≤ T) (hb : ‖b‖ ≤ B)
    (hres : ‖c+d*p-(a+b*p)*p'‖ ≤ Z) :
    ‖a+b*p‖ ≤ (T+B*Z)/δ := by
  have hb0 : 0 ≤ B := (norm_nonneg b).trans hb
  have heq : (a+b*p)*(d-b*p') = (a*d-b*c)+b*(c+d*p-(a+b*p)*p') := by ring
  apply (le_div_iff₀ hδ).mpr
  calc
    _ ≤ ‖a+b*p‖ * ‖d-b*p'‖ := mul_le_mul_of_nonneg_left hden (norm_nonneg _)
    _ = ‖(a*d-b*c)+b*(c+d*p-(a+b*p)*p')‖ := by rw [← norm_mul, heq]
    _ ≤ ‖a*d-b*c‖ + ‖b*(c+d*p-(a+b*p)*p')‖ := norm_add_le ..
    _ ≤ _ := by
      rw [norm_mul]
      exact add_le_add hdet (mul_le_mul hb hres (norm_nonneg _) hb0)

theorem reverse_jet_defect_norm {r : K} : ‖((-r,0) : K × K)‖ = ‖r‖ := by
  change max ‖-r‖ ‖(0 : K)‖ = ‖r‖
  rw [norm_neg, norm_zero, max_eq_left (norm_nonneg _)]

theorem forward_jet_defect_norm {r : K} : ‖((0,-r) : K × K)‖ = ‖r‖ := by
  change max ‖(0 : K)‖ ‖-r‖ = ‖r‖
  rw [norm_neg, norm_zero, max_eq_right (norm_nonneg _)]

end Thin
