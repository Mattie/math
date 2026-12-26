import UpperFinite
import JetsInterpolation
import OAI.NumberTheory.PiExponent.Approximation.FormalMatrixBridge

open scoped BigOperators
open OAI.PiExponent

namespace PiClose

noncomputable def upperFlatten (m : ℕ) :
    MvPolynomial (Fin m) (PowerSeries ℂ) →+* MvPowerSeries (Fin (m + 1)) ℂ :=
  MvPolynomial.eval₂Hom (FormalLogJet.liftSeries m) (fun i => MvPowerSeries.X i.succ)

theorem upperFlatten_monomial {m : ℕ} (e : Fin m →₀ ℕ) (b : PowerSeries ℂ) :
    upperFlatten m (MvPolynomial.monomial e b) =
      FormalLogJet.liftSeries m b * MvPowerSeries.monomial
        (Finsupp.cons 0 e) 1 := by
  rw [upperFlatten, MvPolynomial.eval₂Hom_monomial]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), MvPowerSeries.monomial_one_eq]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ]
  simp [Finsupp.cons]

theorem coeff_upperFlatten {m : ℕ} (p : MvPolynomial (Fin m) (PowerSeries ℂ))
    (d : Fin (m + 1) →₀ ℕ) :
    MvPowerSeries.coeff d (upperFlatten m p) = PowerSeries.coeff (d 0) (p.coeff d.tail) := by
  classical
  suffices h : ∀ (e : Fin m →₀ ℕ) (b : PowerSeries ℂ),
      MvPowerSeries.coeff d (upperFlatten m (MvPolynomial.monomial e b)) =
        PowerSeries.coeff (d 0) ((MvPolynomial.monomial e b).coeff d.tail) by
    rw [p.as_sum]
    simp only [map_sum, MvPolynomial.coeff_sum, h]
  intro e b
  rw [upperFlatten_monomial, MvPowerSeries.coeff_mul_monomial, MvPolynomial.coeff_monomial]
  by_cases he : e = d.tail
  · subst e
    have hle : Finsupp.cons 0 d.tail ≤ d := by
      intro i
      cases i using Fin.cases <;> simp [Finsupp.tail_apply]
    have hd : (d - Finsupp.cons 0 d.tail).tail = 0 := by
      ext i
      simp [Finsupp.tail_apply]
    simp [hle, hd]
  · by_cases hle : Finsupp.cons 0 e ≤ d
    · simp only [ite_eq_right he, ite_eq_left hle, map_zero, mul_one, FormalLogJet.coeff_liftSeries]
      rw [ite_eq_right]
      intro hz
      apply he
      ext i
      have hh := congrArg (fun p : Fin m →₀ ℕ => p i) hz
      have hi := hle i.succ
      simp [Finsupp.tail_apply] at hh hi ⊢
      omega
    · simp [he, hle]

theorem fullPeriodEntry_eq_fullJetCoeff {m K : ℕ}
    (r : Fin m → ℂ) (j : Fin K) (d a : Fin (m + 1) →₀ ℕ) :
    fullPeriodEntry r j.val (d 0) (a 0) d.tail (fun i => a i.succ) =
      fullJetCoeff r j d (MvPolynomial.monomial a 1) := by
  unfold fullPeriodEntry fullJetCoeff
  rw [← coeff_upperFlatten]
  congr 1
  rw [FormalLogJet.formalJet, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ]
  simp [upperFlatten, FormalLogJet.formalLog, jetCentres, add_assoc, add_comm]

end PiClose
