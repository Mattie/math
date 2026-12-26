import MeanEntropyChain
import LawInterface

namespace PiClose.OrdinaryThermalData

noncomputable section

open scoped BigOperators Topology
open Filter

variable {m K : ℕ} (d : OrdinaryThermalData m K)

/-- The conditional log hazards are centered in the zero-temperature limit. -/
theorem law_tendsto_log_hazard_center {l : ℝ} (hl : 0 < l)
    (hvol : (∏ i, (d.v i : ℝ)) * l ^ m = (K : ℝ) * ∏ i, (d.x i : ℝ)) :
    Tendsto (fun θ : ℝ => ∑ i, (d.law θ).expect (fun α =>
      lawLogHazard (d.law θ) l (fun j => (d.x j : ℝ)) θ α i)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := d.exists_degree_lower
  let lo (θ : ℝ) (i : Fin m) := partitionGeom θ (d.v i : ℝ)
  let hi (θ : ℝ) (i : Fin m) := partitionGeom θ ((d.x i : ℝ) / d.c)
  let k (θ : ℝ) (i : Fin m) := θ * (d.x i : ℝ) / l
  have hv (i : Fin m) : (0 : ℝ) < d.v i := by exact_mod_cast d.hv i
  have hx (i : Fin m) : (0 : ℝ) < d.x i := by exact_mod_cast d.hx i
  have h := meanEntropy_center_limit d.law lo hi k (fun θ => Real.exp (θ * C))
    (l := 𝓝[>] (0 : ℝ)) ?_ ?_ (d.tendsto_entropy hl hvol)
  · apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    have hθ' : 0 < θ := hθ
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (d.law θ).expect
    funext α
    unfold meanLogHazard lawLogHazard
    congr 1
    dsimp [k]
    field_simp

  · filter_upwards [self_mem_nhdsWithin] with θ hθ
    have hθ' : 0 < θ := hθ
    refine ⟨d.law_hasRatios hθ' hC, fun i => ?_, Real.exp_pos _, d.law_entropy_integrable θ⟩
    exact ⟨partitionGeom_pos _ _, partitionGeom_lt_one hθ' (hv i),
      (partitionGeom_pos _ _).le, partitionGeom_lt_one hθ' (div_pos (hx i) d.hc),
      div_pos (mul_pos hθ' (hx i)) hl⟩
  · intro i
    have hcont : Continuous (fun θ : ℝ => partitionGeom θ (d.v i : ℝ)) := by
      unfold partitionGeom
      fun_prop
    have hAt := (hcont.continuousAt (x := (0 : ℝ))).continuousWithinAt
      (s := Set.Ioi (0 : ℝ))
    simpa [ContinuousWithinAt, lo, partitionGeom] using hAt

/-- Residual error limit with the entropy centering discharged for the Gibbs law. -/
theorem law_tendsto_residual_error_of_volume (hm : 0 < m) {l : ℝ} (hl : 0 < l)
    (hvol : (∏ i, (d.v i : ℝ)) * l ^ m = (K : ℝ) * ∏ i, (d.x i : ℝ)) :
    Tendsto (fun θ : ℝ =>
      θ * (d.law θ).expect d.W - l * ((m : ℝ) + (m : ℝ) * d.lawResidual θ l))
      (𝓝[>] 0) (𝓝 0) :=
  d.law_tendsto_residual_error hm hl (d.law_tendsto_log_hazard_center hl hvol)

#print axioms law_tendsto_log_hazard_center
#print axioms law_tendsto_residual_error_of_volume

end

end PiClose.OrdinaryThermalData
