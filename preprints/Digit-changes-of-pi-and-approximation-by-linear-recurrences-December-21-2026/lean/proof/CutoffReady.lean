import CutoffEntropy
import MeanGibbsCenter

open Filter
open scoped Topology

namespace PiClose.Run

noncomputable section

variable {a d D : ℝ} {r : Run a d D}

theorem CutoffLattice.ordinary_moments (lat : r.CutoffLattice)
    (hI : r.GrowthInterpolation) (bo : r.GrowthOrdinaryBases)
    (hε : (D+1)/r.t ≤ 1) (hAo0 : 0 ≤ r.growthAo) (hAo : r.growthAo ≤ (D+1)/r.t)
    (hBi : ∀ i, |r.growthBi i| ≤ (D+1)/r.t) :
    ∃ E : ℝ, CutoffOrdinaryMoments lat E := by
  have hl : 0 < r.growthLambdaOrd := Real.exp_pos _
  have hv := r.growthLambdaOrd_volume hI.m_pos hI.K_pos
  have hc := (lat.thermal hI).law_tendsto_log_hazard_center hl hv
  obtain ⟨E, hE, hh, hup⟩ := lat.exists_entropy_cost hI hε hAo0 hAo hBi hc
  exact ⟨E, lat.moments_of_law_bound hI bo hE hh hup⟩

end

end PiClose.Run

namespace PiClose

/-- All analytic inputs for the mixed minors have been discharged.
The sole remaining input is the trial comparison on the actual bases. -/
theorem mixedMinors_of_trial
    (htrial : ∀ {a d D : ℝ} {r : Run a d D} (lat : r.CutoffLattice)
      (hI : r.GrowthInterpolation) (b : r.GrowthFamily) (_bo : r.GrowthOrdinaryBases),
      Run.CutoffTrialBound lat hI b) :
    MixedMinors := by
  apply mixedMinors_of_cutoff_inputs ordinaryProductInterpolation fullProductInterpolation
  intro a d D r hI _ hε hAo0 hAo hBi
  obtain ⟨lat⟩ := r.exists_cutoffLattice
  obtain ⟨bo⟩ := hI.exists_ordinaryBasis
  obtain ⟨b⟩ := hI.exists_growthFamily
  obtain ⟨E, hm⟩ := lat.ordinary_moments hI bo hε hAo0 hAo hBi
  exact ⟨lat, E, b, hm, htrial lat hI b bo⟩

end PiClose

#print axioms PiClose.mixedMinors_of_trial
