import PartitionInterface
import MeanCondition

namespace PiClose

noncomputable section
open scoped BigOperators Topology
open Filter

structure OrdinaryThermalData (m K : ℕ) where
  a : Fin m → ℂ
  x : Fin m → ℚ
  v : Fin m → ℚ
  D : ℕ
  u : Fin m → ℕ
  c : ℝ
  hK : 0 < K
  hx : ∀ i, 0 < x i
  hv : ∀ i, 0 < v i
  hD : 0 < D
  hu : ∀ i, v i = (u i : ℚ) / D
  hc : 0 < c
  interpolation : MeanInterpolation (meanOrdinaryJet (K := K) a) v x c

namespace OrdinaryThermalData
variable {m K : ℕ} (d : OrdinaryThermalData m K)

def exponent (α : Fin m → ℕ) : MeanExp d.x :=
  MeanExp.ofExponent (Finsupp.equivFunOnFinite.symm α)

def F (α : Fin m → ℕ) : ℚ := meanOrder d.a K d.v d.D d.u (d.exponent α)

def W (α : Fin m → ℕ) : ℝ := (jetWeight d.x (d.exponent α).exponent : ℝ)

theorem exists_orderEquiv : ∃ e : (Fin m → ℕ) ≃ Fin K × (Fin m →₀ ℕ),
    ∀ α, d.F α = jetWeight d.v (e α).2 := by
  obtain ⟨b⟩ := d.interpolation.exists_basis d.hv d.hx
  exact partition_ordinary_sample_equiv d.hD d.hu d.hv d.hK d.hx b

def orderEquiv : (Fin m → ℕ) ≃ Fin K × (Fin m →₀ ℕ) :=
  d.exists_orderEquiv.choose

theorem orderEquiv_spec (α : Fin m → ℕ) :
    d.F α = jetWeight d.v (d.orderEquiv α).2 :=
  d.exists_orderEquiv.choose_spec α

def temperature (θ : ℝ) : ℝ := if 0 < θ then θ else 1

theorem temperature_pos (θ : ℝ) : 0 < temperature θ := by
  unfold temperature
  split <;> positivity

def law (θ : ℝ) : MeanLaw (Fin m → ℕ) := by
  let s := temperature θ
  have hs := temperature_pos θ
  have hZ := partitionZ_pos d.orderEquiv d.orderEquiv_spec d.hv d.hK hs
  have h := partition_hasSum_probability
    (partition_hasSum_weight _ d.v d.orderEquiv d.orderEquiv_spec d.hv hs).summable hZ
  exact ⟨partitionProbability d.F s, fun α => div_pos (Real.exp_pos _) hZ,
    h.summable, h.tsum_eq⟩

theorem law_mass {θ : ℝ} (hθ : 0 < θ) (α : Fin m → ℕ) :
    (d.law θ).mass α = partitionProbability d.F θ α := by
  simp [law, temperature, hθ]

theorem W_nonneg (α : Fin m → ℕ) : 0 ≤ d.W α := by
  unfold W jetWeight
  push_cast
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (by exact_mod_cast (d.hx i).le)
    (Nat.cast_nonneg _))

theorem F_nonneg (α : Fin m → ℕ) : 0 ≤ (d.F α : ℝ) := by
  exact_mod_cast meanOrder_nonneg (d.exponent α)

theorem exists_degree_lower : ∃ C : ℝ, 0 ≤ C ∧ ∀ α, d.W α / d.c - C ≤ (d.F α : ℝ) := by
  obtain ⟨C,hC,h⟩ := meanOrder_degree_lower (a := d.a) d.hD d.hu d.hv d.hK d.hx d.hc
    d.interpolation
  exact ⟨C,hC,fun α => h (d.exponent α)⟩

theorem law_integrable_F (θ : ℝ) :
    (d.law θ).Integrable (fun α => (d.F α : ℝ)) := by
  have h := (partition_hasSum_order _ d.v d.orderEquiv d.orderEquiv_spec d.hv
    (temperature_pos θ)).summable.div_const (partitionZ d.F (temperature θ))
  apply h.congr
  intro α
  change _ = partitionWeight d.F (temperature θ) α / partitionZ d.F (temperature θ) * _
  ring

theorem law_integrable_W (θ : ℝ) : (d.law θ).Integrable d.W := by
  obtain ⟨C,_,hC⟩ := d.exists_degree_lower
  have hx (α : Fin m → ℕ) : d.W α ≤ d.c * ((d.F α : ℝ) + C) := by
    simpa only [mul_comm d.c] using (div_le_iff₀ d.hc).mp (sub_le_iff_le_add.mp (hC α))
  let s := temperature θ
  have hs := temperature_pos θ
  have h := partition_summable_cost
    (partition_hasSum_weight _ d.v d.orderEquiv d.orderEquiv_spec d.hv hs).summable
    (partition_hasSum_order _ d.v d.orderEquiv d.orderEquiv_spec d.hv hs).summable d.W_nonneg hx
  apply (h.div_const (partitionZ d.F s)).congr
  intro α
  change _ = partitionWeight d.F s α / partitionZ d.F s * _
  ring

theorem law_expect_F {θ : ℝ} (hθ : 0 < θ) :
    (d.law θ).expect (fun α => (d.F α : ℝ)) = partitionOrderMean d.F θ := by
  unfold MeanLaw.expect partitionOrderMean
  rw [← tsum_div_const]
  apply tsum_congr
  intro α
  rw [d.law_mass hθ, partitionProbability]
  ring

theorem law_expect_W {θ : ℝ} (hθ : 0 < θ) :
    (d.law θ).expect d.W = (∑' α, d.W α * partitionWeight d.F θ α) / partitionZ d.F θ := by
  unfold MeanLaw.expect
  rw [← tsum_div_const]
  apply tsum_congr
  intro α
  rw [d.law_mass hθ, partitionProbability]
  ring

theorem law_entropy {θ : ℝ} (hθ : 0 < θ) :
    (d.law θ).expect (fun α => -Real.log ((d.law θ).mass α)) = partitionEntropy d.F θ := by
  unfold MeanLaw.expect partitionEntropy
  apply tsum_congr
  intro α
  change (d.law θ).mass α * -Real.log ((d.law θ).mass α) = _
  rw [d.law_mass hθ, mul_comm]

theorem tendsto_scaled_expect_F :
    Tendsto (fun θ : ℝ => θ * (d.law θ).expect (fun α => (d.F α : ℝ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (m : ℝ)) := by
  apply (partition_tendsto_scaled_order _ d.v d.orderEquiv d.orderEquiv_spec d.hv d.hK).congr'
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  rw [d.law_expect_F hθ]

theorem tendsto_entropy {l : ℝ} (hl : 0 < l)
    (hvol : (∏ i, (d.v i : ℝ)) * l ^ m = (K : ℝ) * ∏ i, (d.x i : ℝ)) :
    Tendsto (fun θ : ℝ => (d.law θ).expect (fun α => -Real.log ((d.law θ).mass α)) +
      ∑ i, Real.log (θ * (d.x i : ℝ) / l)) (𝓝[>] (0 : ℝ)) (𝓝 (m : ℝ)) := by
  apply (partition_tendsto_entropy_lambda _ d.v (fun i => (d.x i : ℝ))
    d.orderEquiv d.orderEquiv_spec d.hv (fun i => by exact_mod_cast d.hx i) d.hK hl hvol).congr'
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  rw [d.law_entropy hθ]

theorem law_entropy_integrable (θ : ℝ) :
    (d.law θ).Integrable (fun α => -Real.log ((d.law θ).mass α)) := by
  let s := temperature θ
  have hs := temperature_pos θ
  have h := (partition_hasSum_entropy
    (partition_hasSum_weight _ d.v d.orderEquiv d.orderEquiv_spec d.hv hs).summable
    (partition_hasSum_order _ d.v d.orderEquiv d.orderEquiv_spec d.hv hs).summable
    (partitionZ_pos d.orderEquiv d.orderEquiv_spec d.hv d.hK hs)).summable
  exact h.congr (fun α => mul_comm _ _)

end OrdinaryThermalData
end
end PiClose

