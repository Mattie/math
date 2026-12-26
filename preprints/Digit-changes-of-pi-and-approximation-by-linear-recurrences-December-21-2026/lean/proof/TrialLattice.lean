import TrialFinite
import CutoffTrialBridge

namespace PiClose.Run

noncomputable section

variable {a d D : ℝ} {r : Run a d D}

/-- The cutoff trial hypothesis follows from the actual ordinary and full greedy families. -/
theorem CutoffLattice.trial_bound (lat : r.CutoffLattice) (hI : r.GrowthInterpolation)
    (b : r.GrowthFamily)
    (bo : ∀ H : ℚ, MeanCutoffBasis (meanOrdinaryJet (K := r.W.K) r.growthDirection)
      r.growthV r.W.xCast H) :
    CutoffTrialBound lat hI b := by
  apply lat.trial_bound_of_finite hI b bo
  intro n
  let H := lat.cutoff n
  let : Fintype (JetRows r.W.K (fun i => Fin.cases (r.W.κ : ℚ) r.growthV i) H) :=
    meanJetRowsFintype r.growthFullV hI.fullV_pos H
  have hv (i : Fin r.m) : 0 < r.growthV i :=
    mul_pos (r.W.u_pos i) (r.W.xCast_pos i)
  have hκ : (0 : ℚ) < r.W.κ := by exact_mod_cast hI.κ_pos
  exact meanTrial_normalized_cost bo hv (fun i => (r.W.xCast_pos i).le) hκ (b.initial hI H)

theorem CutoffLattice.trial_bound_of_interpolation (lat : r.CutoffLattice)
    (hI : r.GrowthInterpolation) (b : r.GrowthFamily) : CutoffTrialBound lat hI b := by
  have hv (i : Fin r.m) : 0 < r.growthV i :=
    mul_pos (r.W.u_pos i) (r.W.xCast_pos i)
  obtain ⟨bo⟩ := hI.ordinary.exists_basis hv r.W.xCast_pos
  exact lat.trial_bound hI b bo

#print axioms CutoffLattice.trial_bound
#print axioms CutoffLattice.trial_bound_of_interpolation

end

end PiClose.Run

namespace PiClose

open scoped Topology
open Filter

/-- The cutoff-to-minor reduction with the finite trial hypothesis discharged. -/
theorem mixedMinors_of_cutoff_moments
    (ho : OrdinaryProductInterpolation) (hf : FullProductInterpolation)
    (hmean : ∀ {a d D : ℝ} (r : Run a d D) (_hI : r.GrowthInterpolation),
      0 < (D+1)/r.t → (D+1)/r.t ≤ 1 → 0 ≤ r.growthAo →
      r.growthAo ≤ (D+1)/r.t → (∀ i, |r.growthBi i| ≤ (D+1)/r.t) →
      ∃ (lat : r.CutoffLattice) (E : ℝ), Run.CutoffOrdinaryMoments lat E) :
    MixedMinors := by
  apply mixedMinors_of_cutoff_inputs ho hf
  intro a d D r hI h0 h1 hAo0 hAo hBi
  obtain ⟨lat, E, hm⟩ := hmean r hI h0 h1 hAo0 hAo hBi
  obtain ⟨b⟩ := hI.exists_growthFamily
  exact ⟨lat, E, b, hm, lat.trial_bound_of_interpolation hI b⟩

#print axioms mixedMinors_of_cutoff_moments

end PiClose
