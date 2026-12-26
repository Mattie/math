import CutoffIntegrate
import LawInterface

open Filter
open scoped Topology

namespace PiClose.Run

noncomputable section

variable {a d D : ℝ} {r : Run a d D}

def CutoffLattice.thermal (lat : r.CutoffLattice) (hI : r.GrowthInterpolation) :
    OrdinaryThermalData r.m r.W.K where
  a := r.growthDirection
  x := r.W.xCast
  v := r.growthV
  D := lat.L
  u := lat.u
  c := r.W.cOrd
  hK := hI.K_pos
  hx := r.W.xCast_pos
  hv := hI.growthV_pos
  hD := lat.L_pos
  hu := lat.weights
  hc := Real.exp_pos _
  interpolation := hI.ordinary

theorem CutoffLattice.moments_of_law_bound (lat : r.CutoffLattice)
    (hI : r.GrowthInterpolation) (bo : r.GrowthOrdinaryBases) {E : ℝ}
    (hE : 0 ≤ E) (hentropy : r.GrowthEntropyBound E)
    (hupper : ∀ δ > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0,
      θ*((lat.thermal hI).law θ).expect (lat.thermal hI).W ≤ r.cutoffEntropyCost E + δ) :
    CutoffOrdinaryMoments lat E := by
  apply lat.moments_of_cost_bound hI bo hE hentropy
  intro δ hδ
  filter_upwards [hupper δ hδ, self_mem_nhdsWithin] with θ hθ hθp
  rw [(lat.thermal hI).law_expect_W_eq_cutoffThermal (show 0 < θ from hθp)] at hθ
  exact hθ

end

end PiClose.Run

#print axioms PiClose.Run.CutoffLattice.moments_of_law_bound
