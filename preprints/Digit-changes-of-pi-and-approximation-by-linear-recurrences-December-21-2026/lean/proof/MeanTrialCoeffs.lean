import MeanOrderCount
import Mathlib.RingTheory.MvPowerSeries.Rename

namespace PiClose

noncomputable section

open scoped BigOperators

variable {m K : ℕ} {a : Fin m → ℂ}

theorem meanCons_eq_lift (s : ℕ) (β : Fin m →₀ ℕ) :
    Finsupp.cons s β = meanLiftExponent s β := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem meanEmbDomain_eq_cons_zero (β : Fin m →₀ ℕ) :
    Finsupp.embDomain (Fin.succEmb m) β = Finsupp.cons 0 β := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Finsupp.embDomain_of_notMem_range]
    · simp
    · rintro ⟨j, hj⟩
      exact Fin.succ_ne_zero j hj
  · simpa using Finsupp.embDomain_apply_self (Fin.succEmb m) β j

theorem meanCons_eq_single_add (s : ℕ) (β : Fin m →₀ ℕ) :
    Finsupp.cons s β = Finsupp.single 0 s + Finsupp.cons 0 β := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem meanKillCompl_formalLog (m : ℕ) :
    MvPowerSeries.killCompl (Fin.succEmb m) (OAI.PiExponent.FormalLogJet.formalLog m) = 0 := by
  ext β
  rw [MvPowerSeries.coeff_killCompl, meanEmbDomain_eq_cons_zero,
    OAI.PiExponent.FormalLogJet.formalLog, OAI.PiExponent.FormalLogJet.coeff_liftSeries]
  simp

theorem meanKillCompl_fullJet (j : Fin K) (p : MvPolynomial (Fin m) ℂ) :
    MvPowerSeries.killCompl (Fin.succEmb m) (meanFullJet a j (MvPolynomial.rename Fin.succ p)) =
      meanOrdinaryJet a j p := by
  have h : (MvPowerSeries.killCompl (Fin.succEmb m)).comp
      ((meanFullJet a j).comp (MvPolynomial.rename Fin.succ)) = meanOrdinaryJet a j := by
    apply MvPolynomial.algHom_ext
    intro i
    change MvPowerSeries.killCompl (Fin.succEmb m) (meanFullJet a j
      (MvPolynomial.rename Fin.succ (MvPolynomial.X i))) = _
    rw [MvPolynomial.rename_X]
    unfold meanFullJet
    rw [OAI.PiExponent.FormalLogJet.formalJet_X, map_add, map_add, meanKillCompl_formalLog]
    have hx : MvPowerSeries.killCompl (Fin.succEmb m)
        (MvPowerSeries.X (R := ℂ) i.succ) = MvPowerSeries.X i :=
      MvPowerSeries.killCompl_X (e := Fin.succEmb m) i
    simp [meanOrdinaryJet, OAI.PiExponent.OrdinaryAuxiliaryJet.formalJet, hx]
  exact AlgHom.congr_fun h p

def meanTrialPoly (s : ℕ) (p : MvPolynomial (Fin m) ℂ) : MvPolynomial (Fin (m + 1)) ℂ :=
  (MvPolynomial.X 0 - 1) ^ s * MvPolynomial.rename Fin.succ p

theorem meanFullJet_trial (j : Fin K) (s : ℕ) (p : MvPolynomial (Fin m) ℂ) :
    meanFullJet a j (meanTrialPoly s p) =
      MvPowerSeries.monomial (Finsupp.single (0 : Fin (m + 1)) s) 1 *
        meanFullJet a j (MvPolynomial.rename Fin.succ p) := by
  rw [meanTrialPoly, map_mul, map_pow, map_sub, map_one]
  rw [show meanFullJet a j (MvPolynomial.X 0) = 1 + MvPowerSeries.X 0 from
    OAI.PiExponent.FormalLogJet.formalJet_Y _]
  simp only [add_sub_cancel_left]
  congr 1
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, ih, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial,
      one_mul, ← Finsupp.single_add]

theorem meanFullJet_trial_lower (j : Fin K) {r s : ℕ} (hrs : r < s)
    (p : MvPolynomial (Fin m) ℂ) (β : Fin m →₀ ℕ) :
    MvPowerSeries.coeff (Finsupp.cons r β) (meanFullJet a j (meanTrialPoly s p)) = 0 := by
  rw [meanFullJet_trial, MvPowerSeries.coeff_monomial_mul]
  have hn : ¬ Finsupp.single (0 : Fin (m + 1)) s ≤ Finsupp.cons r β := by
    intro h
    exact (not_le_of_gt hrs) (by simpa using h 0)
  simp [hn]

theorem meanFullJet_trial_diag (j : Fin K) (s : ℕ)
    (p : MvPolynomial (Fin m) ℂ) (β : Fin m →₀ ℕ) :
    MvPowerSeries.coeff (Finsupp.cons s β) (meanFullJet a j (meanTrialPoly s p)) =
      MvPowerSeries.coeff β (meanOrdinaryJet a j p) := by
  rw [meanFullJet_trial, meanCons_eq_single_add, MvPowerSeries.coeff_add_monomial_mul,
    one_mul, ← meanEmbDomain_eq_cons_zero, ← MvPowerSeries.coeff_killCompl, meanKillCompl_fullJet]

end

end PiClose


