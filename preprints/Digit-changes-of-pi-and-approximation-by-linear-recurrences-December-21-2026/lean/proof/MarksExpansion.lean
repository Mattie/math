import MarksCurve

namespace PiClose

open scoped BigOperators
open OAI OAI.PiExponent
open CurveValuationCenter CurveContactFamily

noncomputable section

namespace MarksCurve

variable {E : Type*} [Field E] [Algebra ℂ E] [Algebra.EssFiniteType ℂ E]
variable {m K : ℕ} (C : MarksCurve E m K)

def series (p : C.places) (i : Fin (m + 1)) : PowerSeries ℂ :=
  markedExpansion C.places C.trdeg.le p (C.regularCoordinate i)

def translatedSeries (t : Fin m → ℂ) (p : C.places) (i : Fin m) : PowerSeries ℂ :=
  markedExpansion C.places C.trdeg.le p (C.translatedX t i)

theorem translatedSeries_eq (t : Fin m → ℂ) (p : C.places) (i : Fin m) :
    C.translatedSeries t p i = C.series p i.succ - PowerSeries.C (t i) := by
  unfold translatedSeries translatedX series
  rw [map_sub, AlgHom.commutes]
  rfl

theorem series_eq_local (p : C.places) (i : Fin (m + 1)) :
    C.series p i = PlaceLocalRing.expansion C.trdeg.le p.1
      (PlaceCenteredBranch.lift p.1 C.z (fullCenter (C.c (C.centre p))) (C.centered p) i) := rfl

theorem series_constantCoeff (p : C.places) (i : Fin (m + 1)) :
    PowerSeries.constantCoeff (C.series p i) = fullCenter (C.c (C.centre p)) i := by
  rw [C.series_eq_local]
  let := C.residueIntegral p.1
  exact (DVRBranch.expansion_constantCoeff ℂ (PlaceValuationRing.ring p.1) _).trans
    (PlaceCenteredBranch.lift_residue p.1 C.z _ (C.centered p) i)

theorem translatedSeries_constantCoeff (t : Fin m → ℂ) (p : C.places) (i : Fin m) :
    PowerSeries.constantCoeff (C.translatedSeries t p i) = C.c (C.centre p) i - t i := by
  rw [translatedSeries_eq]
  change MvPowerSeries.constantCoeff _ = _
  rw [map_sub]
  change PowerSeries.constantCoeff (C.series p i.succ) -
    PowerSeries.constantCoeff (PowerSeries.C (t i)) = _
  rw [C.series_constantCoeff, fullCenter_succ, PowerSeries.constantCoeff_C]

def jet (p : C.places) : Fin (m + 1) → PowerSeries ℂ :=
  FormalBranchEvaluation.branchCoordinates (C.c (C.centre p)) (C.series p 0)
    (fun i => C.series p i.succ)

theorem jet_order (v : Fin (m + 1) → ℚ) (hv : ∀ i, 0 < v i)
    (p : C.places) (i : Fin (m + 1)) (k : ℕ) (hk : (C.jet p i).order = (k : ℕ∞)) :
    C.mu v p * v i ≤ (k : ℚ) := by
  let := C.residueIntegral p.1
  let cent := C.c (C.centre p)
  let lift := PlaceCenteredBranch.lift p.1 C.z (fullCenter cent) (C.centered p)
  have hne := PlaceCenteredBranch.logLift_nonconstant p.1 C.z cent (C.centered p)
    (CurveContactFamily.nonconstant C.z cent C.hz)
  have hμ : C.mu v p = DVRBranchJet.contact v cent (lift 0) (fun i => lift i.succ) hne := by
    unfold mu contact
    exact dite_eq_left (show p.1 ∈ CurveContactFamily.places C.finiteParameter C.z C.c C.hz from p.2)
  have hjet : C.jet p = DVRBranchJet.coordinates cent (lift 0) (fun i => lift i.succ) := by
    unfold jet DVRBranchJet.coordinates
    congr 1
  rw [hμ]
  exact BranchContact.contact_bound v hv _ _ i k (by simpa only [hjet] using hk)

theorem jet_coeff_zero (v : Fin (m + 1) → ℚ) (hv : ∀ i, 0 < v i)
    (p : C.places) (i : Fin (m + 1)) (k : ℕ) (hk : (k : ℚ) < C.mu v p * v i) :
    PowerSeries.coeff k (C.jet p i) = 0 := by
  apply PowerSeries.coeff_of_lt_order
  by_contra! hle
  have hne : (C.jet p i).order ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
  have ho := ENat.natCast_toNat hne
  rw [← ho] at hle
  have hle' : ((C.jet p i).order.toNat : ℚ) ≤ k := by
    have hnat : (C.jet p i).order.toNat ≤ k := by exact_mod_cast hle
    exact_mod_cast hnat
  exact (not_lt_of_ge ((C.jet_order v hv p i _ ho.symm).trans hle')) hk

theorem jet_eq_translated (t : Fin m → ℂ) (p : C.places) :
    FormalBranchEvaluation.branchCoordinates (fun i => C.c (C.centre p) i - t i)
      (C.series p 0) (C.translatedSeries t p) = C.jet p := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change C.translatedSeries t p i - PowerSeries.C (C.c (C.centre p) i - t i) -
        PowerSeries.subst (C.series p 0 - 1) (PowerSeries.log ℂ) =
      C.series p i.succ - PowerSeries.C (C.c (C.centre p) i) -
        PowerSeries.subst (C.series p 0 - 1) (PowerSeries.log ℂ)
    rw [C.translatedSeries_eq, map_sub]
    ring

theorem log_series_bound (v : Fin (m + 1) → ℚ) (hv : ∀ i, 0 < v i)
    (t : Fin m → ℂ) (p : C.places) (i : Fin m) (k : ℕ)
    (hk : (C.translatedSeries t p i - PowerSeries.C (C.c (C.centre p) i - t i) -
      PowerSeries.subst (C.series p 0 - 1) (PowerSeries.log ℂ)).order = (k : ℕ∞)) :
    C.mu v p * v i.succ ≤ (k : ℚ) := by
  apply C.jet_order v hv p i.succ k
  rw [← C.jet_eq_translated t p]
  exact hk

theorem y_sub_one_bound (v : Fin (m + 1) → ℚ) (hv : ∀ i, 0 < v i)
    (p : C.places) (k : ℕ) (hk : (C.series p 0 - 1).order = (k : ℕ∞)) :
    C.mu v p * v 0 ≤ (k : ℚ) :=
  C.jet_order v hv p 0 k hk

theorem series_y_eq_one (h : C.z 0 = 1) (p : C.places) : C.series p 0 = 1 := by
  have he : C.regularCoordinate 0 = 1 := Subtype.ext h
  unfold series
  rw [he, map_one]

theorem jet_succ_of_y_eq_one (h : C.z 0 = 1) (t : Fin m → ℂ) (p : C.places) (i : Fin m) :
    C.jet p i.succ =
      C.translatedSeries t p i - PowerSeries.C (C.c (C.centre p) i - t i) := by
  rw [← C.jet_eq_translated t p]
  change _ - _ - PowerSeries.subst (C.series p 0 - 1) (PowerSeries.log ℂ) = _
  rw [C.series_y_eq_one h, sub_self,
    PowerSeries.subst_zero_of_constantCoeff_zero PowerSeries.constantCoeff_log, sub_zero]

theorem ordinary_series_bound (h : C.z 0 = 1) (v : Fin (m + 1) → ℚ) (hv : ∀ i, 0 < v i)
    (t : Fin m → ℂ) (p : C.places) (i : Fin m) (k : ℕ)
    (hk : (C.translatedSeries t p i - PowerSeries.C (C.c (C.centre p) i - t i)).order = (k : ℕ∞)) :
    C.mu v p * v i.succ ≤ (k : ℚ) :=
  C.jet_order v hv p i.succ k (by simpa only [C.jet_succ_of_y_eq_one h t p i] using hk)

theorem y_eq_one_of_constant (hC : C.places.Nonempty) (a : ℂ)
    (h : C.z 0 = algebraMap ℂ E a) : C.z 0 = 1 := by
  obtain ⟨p, hp⟩ := hC
  have he := (C.centered ⟨p, hp⟩).constant_coordinate 0 a h
  simpa only [fullCenter_zero, he, map_one] using h

end MarksCurve

end

end PiClose

