import CutoffTrialBridge
import PartitionInterface
import MeanOrderBounds
import JetsProp15

open Filter
open scoped Topology

namespace PiClose.Run

noncomputable section

variable {a d D : ℝ} {r : Run a d D}

def GrowthOrdinaryBases (r : Run a d D) :=
  ∀ H : ℚ, MeanCutoffBasis (meanOrdinaryJet (K := r.W.K) r.growthDirection)
    r.growthV r.W.xCast H

theorem GrowthInterpolation.growthV_pos (_hI : r.GrowthInterpolation) (i : Fin r.m) :
    0 < r.growthV i := mul_pos (r.W.u_pos i) (r.W.xCast_pos i)

theorem GrowthInterpolation.exists_ordinaryBasis (hI : r.GrowthInterpolation) :
    Nonempty r.GrowthOrdinaryBases :=
  hI.ordinary.exists_basis hI.growthV_pos r.W.xCast_pos

theorem CutoffLattice.moments_of_cost_bound (lat : r.CutoffLattice)
    (hI : r.GrowthInterpolation) (bo : r.GrowthOrdinaryBases) {E : ℝ}
    (hE : 0 ≤ E) (hentropy : r.GrowthEntropyBound E)
    (hupper : ∀ δ > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0,
      θ * cutoffThermal lat.order r.cutoffOrdCost lat.L θ ≤ r.cutoffEntropyCost E + δ) :
    CutoffOrdinaryMoments lat E := by
  refine ⟨hE, hentropy, ?_, ?_, hupper⟩
  · intro θ hθ
    obtain ⟨hZ, hF⟩ := partition_ordinary_formulas lat.L_pos lat.weights hI.growthV_pos
      hI.K_pos r.W.xCast_pos bo hθ
    have hZ' : Summable (cutoffBoltzmann lat.order lat.L θ) := by
      apply hZ.summable.congr
      intro i
      simp only [partitionWeight, meanOrder, Rat.cast_div, Rat.cast_natCast,
        cutoffBoltzmann, CutoffLattice.order, cutoffOrdOrder]
    have hF' : Summable (fun i => ((lat.order i : ℝ)/lat.L) * cutoffBoltzmann lat.order lat.L θ i) := by
      simpa only [partitionWeight, meanOrder, Rat.cast_div, Rat.cast_natCast,
        cutoffBoltzmann, CutoffLattice.order, cutoffOrdOrder] using hF.summable
    obtain ⟨C, _, hC⟩ := meanOrder_degree_lower (a := r.growthDirection) (c := r.W.cOrd) lat.L_pos
      lat.weights hI.growthV_pos hI.K_pos r.W.xCast_pos (show 0 < r.W.cOrd from Real.exp_pos _) hI.ordinary
    have hW (i : MeanExp r.W.xCast) :
        r.cutoffOrdCost i ≤ r.W.cOrd * ((lat.order i : ℝ)/lat.L + C) := by
      have h := hC i
      change r.cutoffOrdCost i / r.W.cOrd - C ≤
        ((meanOrder r.growthDirection r.W.K r.growthV lat.L lat.u i : ℚ) : ℝ) at h
      rw [meanOrder, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at h
      change r.cutoffOrdCost i / r.W.cOrd - C ≤ (lat.order i : ℝ)/lat.L at h
      have hp : 0 < r.W.cOrd := Real.exp_pos _
      exact ((div_le_iff₀ hp).1 (sub_le_iff_le_add.1 h)).trans_eq (mul_comm _ _)
    have hW' : Summable (fun i => r.cutoffOrdCost i * cutoffBoltzmann lat.order lat.L θ i) := by
      apply ((hF'.mul_left r.W.cOrd).add (hZ'.mul_left (r.W.cOrd*C))).of_nonneg_of_le
      · intro i
        exact mul_nonneg (r.cutoffOrdCost_nonneg i) (Real.exp_nonneg _)
      · intro i
        exact (mul_le_mul_of_nonneg_right (hW i) (show 0 ≤ cutoffBoltzmann lat.order lat.L θ i from
          Real.exp_nonneg _)).trans_eq (by
          change r.W.cOrd * ((lat.order i : ℝ)/lat.L + C) * cutoffBoltzmann lat.order lat.L θ i =
            r.W.cOrd * (((lat.order i : ℝ)/lat.L) * cutoffBoltzmann lat.order lat.L θ i) +
              (r.W.cOrd*C) * cutoffBoltzmann lat.order lat.L θ i
          ring)
    exact ⟨hZ', hW', hF'⟩
  · have ht := partition_ordinary_scaled_order lat.L_pos lat.weights hI.growthV_pos
      hI.K_pos r.W.xCast_pos bo
    simpa only [partitionOrderMean, partitionZ, partitionWeight, meanOrder, Rat.cast_div,
      Rat.cast_natCast, cutoffThermal, cutoffBoltzmann, CutoffLattice.order, cutoffOrdOrder, M]
      using ht

end

end PiClose.Run

#print axioms PiClose.Run.CutoffLattice.moments_of_cost_bound
