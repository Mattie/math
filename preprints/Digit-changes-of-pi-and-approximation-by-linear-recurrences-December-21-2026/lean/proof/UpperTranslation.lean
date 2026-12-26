import UpperRadius
import OAI.NumberTheory.PiExponent.Approximation.MatrixTranslationBounds
import OAI.NumberTheory.PiExponent.Analysis.DeterminantAnalyticBound

open scoped BigOperators
open OAI.PiExponent OAI.PiExponent.RowTranslation
open OAI.PiExponent.MatrixTranslation
open OAI.PiExponent.AnalyticCollision

namespace PiClose

noncomputable def periodDirection : ℂ := 2 * (Real.pi : ℂ) * Complex.I

noncomputable def fullPeriodEntry {m : ℕ} (r : Fin m → ℂ) (j s l : ℕ)
    (β : Fin m →₀ ℕ) (α : Fin m → ℕ) : ℂ :=
  PowerSeries.coeff s ((MvPolynomial.C ((1 + PowerSeries.X) ^ l) *
    ∏ i, (MvPolynomial.C (PowerSeries.C ((j : ℂ) * r i) + PowerSeries.log ℂ) +
      MvPolynomial.X i) ^ α i).coeff β)

noncomputable def periodScalar {m : ℕ} (r : Fin m → ℂ) (j : ℕ)
    (β γ : Fin m →₀ ℕ) : ℂ :=
  shiftCoefficient (fun i => (j : ℂ) * (r i - periodDirection)) β γ

theorem fullPeriodEntry_translate {m : ℕ} (r : Fin m → ℂ) (j s l : ℕ)
    (β : Fin m →₀ ℕ) (α : Fin m → ℕ) (S : Finset (Fin m →₀ ℕ))
    (hS : (periodMonomial j periodDirection l α).support ⊆ S) :
    fullPeriodEntry r j s l β α = ∑ γ : S, periodScalar r j β γ *
      rowTest s (fun t => PeriodAnalytic.columnFunction l α γ.1
        ((j : ℂ) * periodDirection + Complex.log (1 + t))) := by
  let P := periodMonomial j periodDirection l α
  let ε := fun i => (j : ℂ) * (r i - periodDirection)
  have hshift : shift (fun i => PowerSeries.C (ε i)) P =
      MvPolynomial.C ((1 + PowerSeries.X) ^ l) *
        ∏ i, (MvPolynomial.C (PowerSeries.C ((j : ℂ) * r i) + PowerSeries.log ℂ) +
          MvPolynomial.X i) ^ α i := by
    simp only [P, periodMonomial, map_mul, map_prod, map_pow, map_add, shift_C, shift_X]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    have hc : periodCoordinate j periodDirection + PowerSeries.C (ε i) =
        PowerSeries.C ((j : ℂ) * r i) + PowerSeries.log ℂ := by
      unfold periodCoordinate
      rw [add_right_comm, ← map_add]
      congr 2
      dsimp [ε]
      ring
    congr 1
    calc
      _ = MvPolynomial.C (periodCoordinate j periodDirection + PowerSeries.C (ε i)) +
          MvPolynomial.X i := by rw [map_add]; ac_rfl
      _ = _ := by simp only [hc, map_add, map_mul]
  unfold fullPeriodEntry
  rw [← hshift, coeff_shift_over _ _ _ _ hS, map_sum, ← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro γ hγ
  have hsc : shiftCoefficient (fun i => PowerSeries.C (ε i)) β γ.1 =
      PowerSeries.C (periodScalar r j β γ.1) := by
    simp only [periodScalar, shiftCoefficient_eq, map_prod, map_mul, map_pow, map_natCast, ε]
  rw [hsc, mul_comm, PowerSeries.coeff_C_mul]
  congr 1
  exact PeriodAnalytic.periodMonomial_coeff_eq_rowTest j l s α γ.1

theorem fullPeriodDet_translate {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (r : Fin m → ℂ) (j s l : ι → ℕ) (β : ι → Fin m →₀ ℕ) (α : ι → Fin m → ℕ)
    (S : Finset (Fin m →₀ ℕ))
    (hS : ∀ i k, (periodMonomial (j i) periodDirection (l k) (α k)).support ⊆ S) :
    Matrix.det (fun i k => fullPeriodEntry r (j i) (s i) (l k) (β i) (α k)) =
      ∑ f : ι → S, (∏ i, periodScalar r (j i) (β i) (f i).1) *
        Matrix.det (fun i k => rowTest (s i) (fun t =>
          PeriodAnalytic.columnFunction (l k) (α k) (f i).1
            ((j i : ℂ) * periodDirection + Complex.log (1 + t)))) := by
  classical
  simp_rw [fullPeriodEntry_translate r _ _ _ _ _ S (hS _ _)]
  exact FiniteDeterminantCollision.det_finite_row_sum (fun i : ι => i) _ _

end PiClose

