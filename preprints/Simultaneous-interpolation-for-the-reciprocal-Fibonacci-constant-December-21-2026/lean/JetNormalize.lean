module

public import JetSlope
public import JetTrunc

@[expose] public section

open Polynomial
open scoped PowerSeries

namespace Thin

variable {K : Type*} [Field K]

noncomputable def transferSeriesA (t₁₀ t₁₁ : K[X]) : K⟦X⟧ :=
  -(t₁₀ : K⟦X⟧) * (t₁₁ : K⟦X⟧)⁻¹

noncomputable def transferSeriesB (t₀₀ t₀₁ t₁₀ t₁₁ : K[X]) : K⟦X⟧ :=
  ((t₀₀*t₁₁-t₀₁*t₁₀ : K[X]) : K⟦X⟧) * ((t₁₁ : K⟦X⟧)⁻¹)^2

noncomputable def transferSeriesC (t₀₁ t₁₁ : K[X]) : K⟦X⟧ :=
  (t₀₁ : K⟦X⟧) * (t₁₁ : K⟦X⟧)⁻¹

private theorem coeff_zero_of_X_dvd {p : K[X]} (hp : X ∣ p) : p.coeff 0 = 0 :=
  X_pow_dvd_iff.mp (by simpa only [pow_one] using hp) 0 Nat.zero_lt_one

theorem transferSeriesA_const {t₁₀ t₁₁ : K[X]} (ht : X ∣ t₁₀) :
    PowerSeries.constantCoeff (transferSeriesA t₁₀ t₁₁) = 0 := by
  simp [transferSeriesA, coeff_zero_of_X_dvd ht, Polynomial.constantCoeff_coe]

theorem transferSeriesC_const {t₀₁ t₁₁ : K[X]} (ht : X ∣ t₀₁) :
    PowerSeries.constantCoeff (transferSeriesC t₀₁ t₁₁) = 0 := by
  simp [transferSeriesC, coeff_zero_of_X_dvd ht, Polynomial.constantCoeff_coe]

theorem transferSeriesB_order (t₀₀ t₀₁ t₁₀ t₁₁ : K[X]) {D : ℕ}
    (ht : X^D ∣ t₀₀*t₁₁-t₀₁*t₁₀) :
    PowerSeries.X^D ∣ transferSeriesB t₀₀ t₀₁ t₁₀ t₁₁ := by
  have h := map_dvd Polynomial.coeToPowerSeries.ringHom ht
  rw [map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X] at h
  exact h.mul_right _

theorem transferSeriesB_const {t₀₀ t₀₁ t₁₀ t₁₁ : K[X]} {D : ℕ} (hD : 0 < D)
    (ht : X^D ∣ t₀₀*t₁₁-t₀₁*t₁₀) :
    PowerSeries.constantCoeff (transferSeriesB t₀₀ t₀₁ t₁₀ t₁₁) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact PowerSeries.X_pow_dvd_iff.mp (transferSeriesB_order _ _ _ _ ht) 0 hD

noncomputable def transferSlope (q : K) (t₀₀ t₀₁ t₁₀ t₁₁ : K[X]) : K⟦X⟧ :=
  jetSlope q (transferSeriesA t₁₀ t₁₁) (transferSeriesB t₀₀ t₀₁ t₁₀ t₁₁)
    (transferSeriesC t₀₁ t₁₁)

@[simp] theorem transferSlope_const (q : K) (t₀₀ t₀₁ t₁₀ t₁₁ : K[X]) :
    PowerSeries.constantCoeff (transferSlope q t₀₀ t₀₁ t₁₀ t₁₁) = 0 := by
  rw [transferSlope, jetSlope_const]

theorem transferSlope_formal (q : K) {t₀₀ t₀₁ t₁₀ t₁₁ : K[X]} {D : ℕ}
    (hq : ∀ n : ℕ, 0 < n → q^n ≠ 1)
    (hD : 0 < D) (ht₁₀ : X ∣ t₁₀) (ht₀₁ : X ∣ t₀₁)
    (hb0 : X^D ∣ t₀₀*t₁₁-t₀₁*t₁₀) (ht : t₁₁.coeff 0 ≠ 0) :
    let w := transferSlope q t₀₀ t₀₁ t₁₀ t₁₁
    (t₁₀ : K⟦X⟧) + (t₁₁ : K⟦X⟧)*w -
      ((t₀₀ : K⟦X⟧) + (t₀₁ : K⟦X⟧)*w) * PowerSeries.rescale q w = 0 := by
  let t : K⟦X⟧ := t₁₁
  let a := transferSeriesA t₁₀ t₁₁
  let b := transferSeriesB t₀₀ t₀₁ t₁₀ t₁₁
  let c := transferSeriesC t₀₁ t₁₁
  let w := jetSlope q a b c
  have hrec : (w-a)*(1-c*PowerSeries.rescale q w) = b*PowerSeries.rescale q w :=
    jetSlope_recurrence q a b c hq (transferSeriesA_const ht₁₀)
      (transferSeriesB_const hD hb0) (transferSeriesC_const ht₀₁)
  have ht0 : PowerSeries.constantCoeff t ≠ 0 := by simpa [t, Polynomial.constantCoeff_coe] using ht
  have hInv : t⁻¹*t = 1 := PowerSeries.inv_mul_cancel t ht0
  have h10 : -a*t = (t₁₀ : K⟦X⟧) := by
    change -(-(t₁₀ : K⟦X⟧)*t⁻¹)*t = _
    rw [← neg_mul, neg_neg, mul_assoc, hInv, mul_one]
  have h01 : c*t = (t₀₁ : K⟦X⟧) := by
    change ((t₀₁ : K⟦X⟧)*t⁻¹)*t = _
    rw [mul_assoc, hInv, mul_one]
  have hb : b*(t*t) = (t₀₀ : K⟦X⟧)*t-(t₀₁ : K⟦X⟧)*(t₁₀ : K⟦X⟧) := by
    simp only [b, transferSeriesB, Polynomial.coe_mul, Polynomial.coe_sub]
    change (((t₀₀ : K⟦X⟧)*t-(t₀₁ : K⟦X⟧)*(t₁₀ : K⟦X⟧))*t⁻¹^2)*(t*t) = _
    rw [mul_assoc, show t⁻¹^2*(t*t) = (t⁻¹*t)^2 by ring, hInv, one_pow, mul_one]
  have h00 : (b-a*c)*t = (t₀₀ : K⟦X⟧) := by
    have htne : t ≠ 0 := fun h => ht0 (by rw [h, map_zero])
    apply mul_right_cancel₀ htne
    calc
      _ = b*(t*t) + (-a*t)*(c*t) := by ring
      _ = _ := by rw [hb, h10, h01]; ring
  change (t₁₀ : K⟦X⟧) + t*w -
    ((t₀₀ : K⟦X⟧) + (t₀₁ : K⟦X⟧)*w) * PowerSeries.rescale q w = 0
  rw [← h00, ← h10, ← h01]
  linear_combination t*hrec

theorem transferSlope_trunc (q : K) {t₀₀ t₀₁ t₁₀ t₁₁ : K[X]} {D : ℕ}
    (hq : ∀ n : ℕ, 0 < n → q^n ≠ 1)
    (hD : 0 < D) (ht₁₀ : X ∣ t₁₀) (ht₀₁ : X ∣ t₀₁)
    (hb0 : X^D ∣ t₀₀*t₁₁-t₀₁*t₁₀) (ht : t₁₁.coeff 0 ≠ 0) (J : ℕ) :
    X^J ∣ jetResidual q t₀₀ t₀₁ t₁₀ t₁₁ ((transferSlope q t₀₀ t₀₁ t₁₀ t₁₁).trunc J) :=
  trunc_jetResidual_of_formal q t₀₀ t₀₁ t₁₀ t₁₁ _ J
    (transferSlope_formal q hq hD ht₁₀ ht₀₁ hb0 ht)

end Thin
