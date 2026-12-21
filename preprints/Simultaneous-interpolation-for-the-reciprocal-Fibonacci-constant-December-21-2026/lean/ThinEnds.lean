module

public import ThinPrimitive
public import ThinBounds

@[expose] public section

open Polynomial

namespace Thin

variable {K : Type*} [Field K]

noncomputable def reflectRow (N : ℕ) (A : K[X] × K[X]) : K[X] × K[X] :=
  (A.1.reflect N, A.2.reflect N)

/-- Reflecting the degree-`N` argument turns the scale into its inverse
and contributes the scalar `c^N`. -/
theorem reflect_scaled_argument {p : K[X]} {N : ℕ} (hp : p.natDegree ≤ N)
    {c : K} (hc : c ≠ 0) :
    (p.comp (C c * X)).reflect N =
      C (c^N) * (p.reflect N).comp (C (c⁻¹) * X) := by
  ext i
  simp only [coeff_reflect, comp_C_mul_X_coeff, coeff_C_mul, inv_pow]
  by_cases hi : i ≤ N
  · rw [revAt_le hi, pow_sub₀ c hc hi]
    ring
  · rw [revAt_eq_self_of_lt (lt_of_not_ge hi),
      coeff_eq_zero_of_natDegree_lt (hp.trans_lt (lt_of_not_ge hi))]
    ring

theorem natDegree_scaled_argument_le (p : K[X]) (c : K) :
    (p.comp (C c * X)).natDegree ≤ p.natDegree := by
  rw [natDegree_comp]
  have h : (C c * X).natDegree ≤ 1 := by
    calc
      _ ≤ (C c).natDegree + (X : K[X]).natDegree := natDegree_mul_le
      _ = 1 := by simp
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left p.natDegree h

theorem transferRow_natDegree_le (c : K) {A : K[X] × K[X]} {N M : ℕ}
    {t₀₀ t₀₁ t₁₀ t₁₁ : K[X]}
    (ha₁ : A.1.natDegree ≤ N) (ha₂ : A.2.natDegree ≤ N)
    (ht₀₀ : t₀₀.natDegree ≤ M) (ht₀₁ : t₀₁.natDegree ≤ M)
    (ht₁₀ : t₁₀.natDegree ≤ M) (ht₁₁ : t₁₁.natDegree ≤ M) :
    (transferRow c t₀₀ t₀₁ t₁₀ t₁₁ A).1.natDegree ≤ N + M ∧
      (transferRow c t₀₀ t₀₁ t₁₀ t₁₁ A).2.natDegree ≤ N + M := by
  have hA₁ := (natDegree_scaled_argument_le A.1 c).trans ha₁
  have hA₂ := (natDegree_scaled_argument_le A.2 c).trans ha₂
  have hmul {p t : K[X]} (hp : p.natDegree ≤ N) (ht : t.natDegree ≤ M) :
      (p*t).natDegree ≤ N + M := (natDegree_mul_le ..).trans (Nat.add_le_add hp ht)
  simp only [transferRow]
  refine ⟨?_, ?_⟩
  · exact (natDegree_add_le _ _).trans (max_le (hmul hA₁ ht₀₀) (hmul hA₂ ht₁₀))
  · exact (natDegree_add_le _ _).trans (max_le (hmul hA₁ ht₀₁) (hmul hA₂ ht₁₁))

theorem reflect_transferRow {c : K} (hc : c ≠ 0) {A : K[X] × K[X]} {N M : ℕ}
    {t₀₀ t₀₁ t₁₀ t₁₁ : K[X]}
    (ha₁ : A.1.natDegree ≤ N) (ha₂ : A.2.natDegree ≤ N)
    (ht₀₀ : t₀₀.natDegree ≤ M) (ht₀₁ : t₀₁.natDegree ≤ M)
    (ht₁₀ : t₁₀.natDegree ≤ M) (ht₁₁ : t₁₁.natDegree ≤ M) :
    reflectRow (N + M) (transferRow c t₀₀ t₀₁ t₁₀ t₁₁ A) =
      rowScale (C (c^N)) (transferRow c⁻¹ (t₀₀.reflect M) (t₀₁.reflect M)
        (t₁₀.reflect M) (t₁₁.reflect M) (reflectRow N A)) := by
  have hA₁ := (natDegree_scaled_argument_le A.1 c).trans ha₁
  have hA₂ := (natDegree_scaled_argument_le A.2 c).trans ha₂
  apply Prod.ext
  · simp only [reflectRow, transferRow, rowScale, reflect_add,
      reflect_mul _ _ hA₁ ht₀₀, reflect_mul _ _ hA₂ ht₁₀,
      reflect_scaled_argument ha₁ hc, reflect_scaled_argument ha₂ hc]
    ring
  · simp only [reflectRow, transferRow, rowScale, reflect_add,
      reflect_mul _ _ hA₁ ht₀₁, reflect_mul _ _ hA₂ ht₁₁,
      reflect_scaled_argument ha₁ hc, reflect_scaled_argument ha₂ hc]
    ring

theorem reflect_rowDet {A B : K[X] × K[X]} {N M : ℕ}
    (ha₁ : A.1.natDegree ≤ N) (ha₂ : A.2.natDegree ≤ N)
    (hb₁ : B.1.natDegree ≤ M) (hb₂ : B.2.natDegree ≤ M) :
    (rowDet A B).reflect (N + M) = rowDet (reflectRow N A) (reflectRow M B) := by
  simp only [rowDet, reflectRow, reflect_sub, reflect_mul _ _ ha₁ hb₂,
    reflect_mul _ _ ha₂ hb₁]

theorem dvd_at_scaled_transfer {c : K} {A : K[X] × K[X]} {J : ℕ}
    {t₀₀ t₀₁ t₁₀ t₁₁ w s : K[X]}
    (hA : X^J ∣ contract A 1 w)
    (h₀ : X^J ∣ t₀₀ + t₀₁*w - s)
    (h₁ : X^J ∣ t₁₀ + t₁₁*w - s*(w.comp (C c * X))) :
    X^J ∣ rowDet A (transferRow c t₀₀ t₀₁ t₁₀ t₁₁ A) := by
  have hs := X_pow_dvd_scaled_contract c hA
  exact dvd_shifted_rowDet (A := A)
    (B := (A.1.comp (C c * X), A.2.comp (C c * X))) hA hs h₀ h₁

set_option maxHeartbeats 500000 in
/-- Degree and Taylor-end conditions for the determinant after clearing
a Laurent pole. The recurrence hypotheses state the two coordinates of
the local column transfer modulo the required Taylor length. -/
theorem shifted_det_end_bounds {c : K} (hc : c ≠ 0) {A : K[X] × K[X]} {N H J : ℕ}
    {t₀₀ t₀₁ t₁₀ t₁₁ w₀ wInf s₀ sInf : K[X]}
    (ha₁ : A.1.natDegree ≤ N) (ha₂ : A.2.natDegree ≤ N)
    (ht₀₀ : t₀₀.natDegree ≤ 2*H) (ht₀₁ : t₀₁.natDegree ≤ 2*H)
    (ht₁₀ : t₁₀.natDegree ≤ 2*H) (ht₁₁ : t₁₁.natDegree ≤ 2*H)
    (hA₀ : X^J ∣ contract A 1 w₀) (hAInf : X^J ∣ contract (reflectRow N A) 1 wInf)
    (h₀₀ : X^J ∣ t₀₀ + t₀₁*w₀ - s₀)
    (h₀₁ : X^J ∣ t₁₀ + t₁₁*w₀ - s₀*(w₀.comp (C c * X)))
    (hInf₀ : X^J ∣ t₀₀.reflect (2*H) + t₀₁.reflect (2*H)*wInf - sInf)
    (hInf₁ : X^J ∣ t₁₀.reflect (2*H) + t₁₁.reflect (2*H)*wInf -
      sInf*(wInf.comp (C (c⁻¹) * X))) :
    let p := rowDet A (transferRow c t₀₀ t₀₁ t₁₀ t₁₁ A)
    X^J ∣ p ∧ p.natDegree ≤ 2*(N+H) ∧ X^J ∣ p.reflect (2*(N+H)) := by
  let B := transferRow c t₀₀ t₀₁ t₁₀ t₁₁ A
  let p := rowDet A B
  obtain ⟨hb₁, hb₂⟩ := transferRow_natDegree_le c ha₁ ha₂ ht₀₀ ht₀₁ ht₁₀ ht₁₁
  have hNM : 2*(N+H) = N+(N+2*H) := by omega
  change X^J ∣ p ∧ p.natDegree ≤ 2*(N+H) ∧ X^J ∣ p.reflect (2*(N+H))
  refine ⟨?_, hNM.symm ▸ natDegree_bound_rowDet ha₁ ha₂ hb₁ hb₂, ?_⟩
  · exact dvd_at_scaled_transfer (c := c) (A := A) hA₀ h₀₀ h₀₁
  · rw [hNM, show p = rowDet A B from rfl, reflect_rowDet ha₁ ha₂ hb₁ hb₂]
    rw [reflect_transferRow hc ha₁ ha₂ ht₀₀ ht₀₁ ht₁₀ ht₁₁]
    have hd := dvd_at_scaled_transfer (c := c⁻¹) (A := reflectRow N A) hAInf hInf₀ hInf₁
    have hscale (R S : K[X] × K[X]) (f : K[X]) :
        rowDet R (rowScale f S) = f * rowDet R S := by simp only [rowDet, rowScale]; ring
    rw [hscale]
    exact hd.mul_left _

end Thin
