import LowerFinite

namespace PiClose

open scoped BigOperators
open OAI.PiExponent
open RowTranslation

noncomputable section

variable {m : ℕ}

def lowerFullImage (r : Fin m → ℂ) (j l : ℕ) (α : Fin m → ℕ) :
    MvPolynomial (Fin m) (PowerSeries ℂ) :=
  MvPolynomial.C ((1 + PowerSeries.X) ^ l) *
    ∏ a, (MvPolynomial.C (PowerSeries.C ((j : ℂ) * r a) + PowerSeries.log ℂ) +
      MvPolynomial.X a) ^ α a

def lowerTail (T : Fin m → ℕ) (a : Fin m) : PowerSeries ℂ :=
  tail (T a) (PowerSeries.log ℂ)

theorem lowerTruncatedImage_eq_shift (r : Fin m → ℂ) (T : Fin m → ℕ)
    (j l : ℕ) (α : Fin m → ℕ) :
    MatrixTranslation.formalMonomialImage r T j l α =
      shift (lowerTail T) (lowerFullImage r j l α) := by
  simp only [MatrixTranslation.formalMonomialImage, InterpolationMatrix.monomialImage,
    lowerFullImage, map_mul, map_prod, map_pow, map_add, shift_C, shift_X, MvPolynomial.map_C,
    MvPolynomial.map_X, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C,
    Polynomial.coe_one, Polynomial.coe_X]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have he : (InterpolationMatrix.truncatedLog (T i) : PowerSeries ℂ) =
      PowerSeries.log ℂ + lowerTail T i := by
    simp only [lowerTail, tail, InterpolationMatrix.truncatedLog]
    ring
  rw [he, map_add]
  ring

def lowerShiftScalar (T : Fin m → ℕ) (s t : ℕ) (β γ : Fin m →₀ ℕ) : ℂ :=
  if t ≤ s then PowerSeries.coeff (s - t) (shiftCoefficient (lowerTail T) β γ) else 0

theorem lowerShiftScalar_diag (T : Fin m → ℕ) (s : ℕ) (β : Fin m →₀ ℕ) :
    lowerShiftScalar T s s β β = 1 := by
  simp [lowerShiftScalar, shiftCoefficient_eq]

theorem lowerShiftScalar_nonzero (T : Fin m → ℕ) (s t : ℕ) (β γ : Fin m →₀ ℕ)
    (h : lowerShiftScalar T s t β γ ≠ 0) :
    t ≤ s ∧ (∀ a, β a ≤ γ a) ∧ (∑ a, (γ a - β a) * T a) ≤ s - t := by
  have ht : t ≤ s := by
    by_contra! hh
    exact h (ite_eq_right (not_le.mpr hh))
  rw [lowerShiftScalar, ite_eq_left ht, shiftCoefficient_eq] at h
  have hb : ∀ a, β a ≤ γ a := by
    intro a
    by_contra! ha
    have hz : (∏ b, ((γ b).choose (β b) : PowerSeries ℂ) *
        lowerTail T b ^ (γ b - β b)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ a)
      rw [Nat.choose_eq_zero_of_lt ha, Nat.cast_zero, zero_mul]
    exact h (by rw [hz, map_zero])
  refine ⟨ht, hb, ?_⟩
  have hprod : PowerSeries.coeff (s - t) (∏ a, lowerTail T a ^ (γ a - β a)) ≠ 0 := by
    intro hz
    apply h
    have he : (∏ a, ((γ a).choose (β a) : PowerSeries ℂ) *
        lowerTail T a ^ (γ a - β a)) =
        PowerSeries.C ((∏ a, (γ a).choose (β a) : ℕ) : ℂ) *
          ∏ a, lowerTail T a ^ (γ a - β a) := by
      rw [Finset.prod_mul_distrib]
      simp only [Nat.cast_prod, map_prod, map_natCast]
    rw [he, PowerSeries.coeff_C_mul, hz, mul_zero]
  exact tail_budget_nat Finset.univ T (fun a => γ a - β a) (fun _ => PowerSeries.log ℂ) _ hprod

theorem lowerShiftScalar_lt (T : Fin m → ℕ) (hT : ∀ a, 0 < T a)
    (s t : ℕ) (β γ : Fin m →₀ ℕ) (h : lowerShiftScalar T s t β γ ≠ 0)
    (hne : (t, γ) ≠ (s, β)) : t < s := by
  obtain ⟨ht, hb, hbudget⟩ := lowerShiftScalar_nonzero T s t β γ h
  by_contra! hts
  have hst : t = s := by omega
  apply hne
  refine Prod.ext hst (Finsupp.ext fun a => ?_)
  have hsingle := Finset.single_le_sum
    (s := (Finset.univ : Finset (Fin m))) (f := fun a => (γ a - β a) * T a)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  rw [hst, Nat.sub_self] at hbudget
  have hz : (γ a - β a) * T a = 0 := Nat.eq_zero_of_le_zero (hsingle.trans hbudget)
  exact Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp ((Nat.mul_eq_zero.mp hz).resolve_right (hT a).ne')) (hb a)

theorem lowerShiftScalar_weight_le (T : Fin m → ℕ) (κ : ℝ) (v : Fin m → ℝ)
    (hκ : 0 < κ) (hT : ∀ a, v a ≤ κ * T a) (s t : ℕ) (β γ : Fin m →₀ ℕ)
    (h : lowerShiftScalar T s t β γ ≠ 0) :
    κ * t + (∑ a, v a * γ a) ≤ κ * s + (∑ a, v a * β a) := by
  obtain ⟨ht, hb, hbudget⟩ := lowerShiftScalar_nonzero T s t β γ h
  have hdiff : (∑ a, v a * ((γ a : ℝ) - β a)) ≤ κ * ((s : ℝ) - t) := by
    have hb' : (∑ a, ((γ a - β a) * T a : ℕ) : ℝ) ≤ (s - t : ℕ) := by
      exact_mod_cast hbudget
    calc
      _ ≤ ∑ a, κ * (((γ a - β a) * T a : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro a _
        rw [Nat.cast_mul, Nat.cast_sub (hb a)]
        nlinarith [mul_le_mul_of_nonneg_right (hT a)
          (sub_nonneg.mpr (show (β a : ℝ) ≤ γ a by exact_mod_cast hb a))]
      _ ≤ _ := by
        rw [← Finset.mul_sum, Nat.cast_sub ht] at *
        exact mul_le_mul_of_nonneg_left hb' hκ.le
  have hh : (∑ a, v a * ((γ a : ℝ) - β a)) =
      (∑ a, v a * (γ a : ℝ)) - ∑ a, v a * (β a : ℝ) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hh] at hdiff
  linarith

end

end PiClose

