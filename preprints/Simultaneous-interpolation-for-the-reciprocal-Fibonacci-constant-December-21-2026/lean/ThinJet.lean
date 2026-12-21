module

public import ThinTransfer
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Polynomial

namespace Thin

variable {K : Type*} [Field K]

/-- The residual obtained by eliminating the scalar in a two-coordinate
projective transfer relation. -/
noncomputable def jetResidual (c : K) (t₀₀ t₀₁ t₁₀ t₁₁ w : K[X]) : K[X] :=
  t₁₀ + t₁₁*w - (t₀₀ + t₀₁*w) * w.comp (C c * X)

theorem dvd_scaled_argument {p : K[X]} {J : ℕ} (c : K) (h : X^J ∣ p) :
    X^J ∣ p.comp (C c * X) := by
  rw [X_pow_dvd_iff] at h ⊢
  intro i hi
  rw [comp_C_mul_X_coeff, h i hi, zero_mul]

/-- A perturbation invisible up to depth `J` changes the residual at
depth `J` only through multiplication by the bottom-right entry. -/
theorem jetResidual_perturb (c : K) {t₀₀ t₀₁ t₁₀ t₁₁ w δ : K[X]} {J : ℕ}
    (h₀₀ : X ∣ t₀₀) (h₀₁ : X ∣ t₀₁) (hδ : X^J ∣ δ) :
    X^(J+1) ∣ jetResidual c t₀₀ t₀₁ t₁₀ t₁₁ (w+δ) -
      (jetResidual c t₀₀ t₀₁ t₁₀ t₁₁ w + t₁₁*δ) := by
  have hShift := dvd_scaled_argument c hδ
  have hmul {p q : K[X]} (hp : X ∣ p) (hq : X^J ∣ q) : X^(J+1) ∣ p*q := by
    rw [pow_succ']
    exact mul_dvd_mul hp hq
  have ha := (hmul h₀₁ hδ).mul_right ((w+δ).comp (C c * X))
  have hb : X^(J+1) ∣ (t₀₀+t₀₁*w) * δ.comp (C c * X) :=
    hmul (dvd_add h₀₀ (h₀₁.mul_right w)) hShift
  convert dvd_neg.mpr (dvd_add ha hb) using 1
  simp only [jetResidual, add_comp]
  ring

theorem exists_projective_jet (c : K) {t₀₀ t₀₁ t₁₀ t₁₁ : K[X]}
    (h₀₀ : X ∣ t₀₀) (h₀₁ : X ∣ t₀₁) (h₁₁ : t₁₁.coeff 0 ≠ 0) (J : ℕ) :
    ∃ w : K[X], X^J ∣ jetResidual c t₀₀ t₀₁ t₁₀ t₁₁ w := by
  induction J with
  | zero => exact ⟨0, by simp⟩
  | succ J ih =>
    obtain ⟨w, hw⟩ := ih
    let r := jetResidual c t₀₀ t₀₁ t₁₀ t₁₁ w
    let d := -(r.coeff J) / t₁₁.coeff 0
    let δ := C d * X^J
    have hδ : X^J ∣ δ := dvd_mul_left _ _
    have hp := jetResidual_perturb (t₁₀ := t₁₀) (t₁₁ := t₁₁) (w := w) c h₀₀ h₀₁ hδ
    refine ⟨w+δ, X_pow_dvd_iff.mpr ?_⟩
    intro i hi
    have heq := X_pow_dvd_iff.mp hp i hi
    rw [coeff_sub, sub_eq_zero, coeff_add] at heq
    rw [heq]
    by_cases hieq : i = J
    · subst i
      have hcoef : (t₁₁*δ).coeff J = d * t₁₁.coeff 0 := by
        rw [show t₁₁*δ = (C d * t₁₁) * X^J by dsimp [δ]; ring]
        simpa only [zero_add, coeff_C_mul] using coeff_mul_X_pow (C d * t₁₁) J 0
      rw [hcoef]
      change r.coeff J + (-(r.coeff J) / t₁₁.coeff 0) * t₁₁.coeff 0 = 0
      rw [div_mul_cancel₀ _ h₁₁, add_neg_cancel]
    · have hil : i < J := by omega
      rw [X_pow_dvd_iff.mp hw i hil, X_pow_dvd_iff.mp (hδ.mul_left t₁₁) i hil, zero_add]

theorem isCoprime_X_sub_C_of_eval_ne_zero {p : K[X]} {a : K} (h : p.eval a ≠ 0) :
    IsCoprime (X - C a) p := by
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := a)
  refine ⟨-(C ((p.eval a)⁻¹) * q), C ((p.eval a)⁻¹), ?_⟩
  calc
    _ = C ((p.eval a)⁻¹) * C (p.eval a) := by
      linear_combination C ((p.eval a)⁻¹) * hq
    _ = 1 := by rw [← C_mul, inv_mul_cancel₀ h, C_1]
theorem projective_jet_unique (c : K) {t₀₀ t₀₁ t₁₀ t₁₁ w z : K[X]}
    (h₀₀ : X ∣ t₀₀) (h₀₁ : X ∣ t₀₁) (h₁₁ : t₁₁.coeff 0 ≠ 0) {J : ℕ}
    (hw : X^J ∣ jetResidual c t₀₀ t₀₁ t₁₀ t₁₁ w)
    (hz : X^J ∣ jetResidual c t₀₀ t₀₁ t₁₀ t₁₁ z) : X^J ∣ z-w := by
  have hC : IsCoprime (X : K[X]) t₁₁ := by
    simpa [eval_zero] using isCoprime_X_sub_C_of_eval_ne_zero (a := 0) (p := t₁₁)
      (by exact (coeff_zero_eq_eval_zero t₁₁) ▸ h₁₁)
  induction J with
  | zero => simp
  | succ J ih =>
    have hdiv : (X : K[X])^J ∣ X^(J+1) := pow_dvd_pow _ (Nat.le_succ _)
    have hzW := ih (hdiv.trans hw) (hdiv.trans hz)
    have hd := jetResidual_perturb (t₁₀ := t₁₀) (t₁₁ := t₁₁) (w := w) c h₀₀ h₀₁ hzW
    rw [show w+(z-w) = z by ring] at hd
    have hmul : X^(J+1) ∣ t₁₁*(z-w) := by
      convert dvd_sub (dvd_sub hz hw) hd using 1
      ring
    exact hC.pow_left.dvd_of_dvd_mul_left hmul

end Thin
