import PartitionLimits
import CutoffTheta

namespace PiClose

noncomputable section
open scoped BigOperators Topology
open Filter

theorem partition_tendsto_entropy_lambda {A : Type} {n K : ℕ}
    (F : A → ℚ) (v : Fin n → ℚ) (x : Fin n → ℝ) (e : A ≃ Fin K × (Fin n →₀ ℕ))
    (he : ∀ a, F a = jetWeight v (e a).2) (hv : ∀ i, 0 < v i) (hx : ∀ i, 0 < x i)
    (hK : 0 < K) {l : ℝ} (hl : 0 < l)
    (hvol : (∏ i, (v i : ℝ)) * l ^ n = (K : ℝ) * ∏ i, x i) :
    Tendsto (fun θ : ℝ => partitionEntropy F θ +
      ∑ i, Real.log (θ * x i / l)) (𝓝[>] (0 : ℝ)) (𝓝 (n : ℝ)) := by
  have h := partition_tendsto_entropy F v e he hv hK
  have hv' (i : Fin n) : (0 : ℝ) < v i := by exact_mod_cast hv i
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hpv := Finset.prod_pos (s := (Finset.univ : Finset (Fin n))) (fun i _ => hv' i)
  have hpx := Finset.prod_pos (s := (Finset.univ : Finset (Fin n))) (fun i _ => hx i)
  have hl' := congrArg Real.log hvol
  rw [Real.log_mul hpv.ne' (pow_pos hl _).ne', Real.log_mul hK'.ne' hpx.ne',
    Real.log_prod (fun i _ => (hv' i).ne'), Real.log_prod (fun i _ => (hx i).ne'),
    Real.log_pow] at hl'
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hp : 0 < θ := hθ
  simp_rw [Real.log_div (mul_pos hp (hx _)).ne' hl.ne',
    Real.log_mul hp.ne' (hx _).ne', Real.log_mul hp.ne' (hv' _).ne',
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  linarith only [hl']

/-- Probability and both moments on the discrete cutoff lattice. -/
theorem partition_lattice_summable {A : Type} {n K D : ℕ}
    (f : A → ℕ) (v : Fin n → ℚ) (e : A ≃ Fin K × (Fin n →₀ ℕ))
    (he : ∀ a, (f a : ℚ) / D = jetWeight v (e a).2)
    (hv : ∀ i, 0 < v i) (hD : 0 < D)
    (W : A → ℝ) (hW : ∀ a, 0 ≤ W a) {c C : ℝ}
    (hcost : ∀ a, W a ≤ c * ((f a : ℝ) / D + C))
    {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    Summable (fun a => q ^ f a) ∧
    Summable (fun a => (f a : ℝ) * q ^ f a) ∧
    Summable (fun a => ((D : ℝ) * W a) * q ^ f a) := by
  let F := fun a => (f a : ℚ) / D
  let θ := -(D : ℝ) * Real.log q
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hθ : 0 < θ := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hD') (Real.log_neg hq hq')
  have hw (a : A) : partitionWeight F θ a = q ^ f a := by
    simpa only [partitionWeight, F, Rat.cast_div, Rat.cast_natCast, cutoffBoltzmann, θ]
      using cutoffBoltzmann_log hD hq f a
  have hs := (partition_hasSum_weight F v e he hv hθ).summable
  have hf := (partition_hasSum_order F v e he hv hθ).summable
  have hFw := partition_summable_cost hs hf hW (fun a => by
    simpa only [F, Rat.cast_div, Rat.cast_natCast] using hcost a)
  refine ⟨hs.congr hw, ?_, ?_⟩
  · apply (hf.mul_left (D : ℝ)).congr
    intro a
    rw [hw]
    dsimp [F]
    push_cast
    rw [← mul_assoc]
    congr 1
    field_simp
  · exact (hFw.mul_left (D : ℝ)).congr (fun a => by rw [← mul_assoc, hw])

theorem partition_lattice_tendsto_order {A : Type} {n K D : ℕ}
    (f : A → ℕ) (v : Fin n → ℚ) (e : A ≃ Fin K × (Fin n →₀ ℕ))
    (he : ∀ a, (f a : ℚ) / D = jetWeight v (e a).2)
    (hv : ∀ i, 0 < v i) (hK : 0 < K) (hD : 0 < D) :
    Tendsto (fun q => (1-q) * cutoffMoment f (fun a => (f a : ℝ)) q)
      (𝓝[<] (1 : ℝ)) (𝓝 (n : ℝ)) := by
  let F := fun a => (f a : ℚ) / D
  have h := partition_tendsto_scaled_order F v e he hv hK
  have hh : Tendsto (fun θ : ℝ => θ * cutoffThermal f (fun a => (f a : ℝ) / D) D θ)
      (𝓝[>] (0 : ℝ)) (𝓝 (n : ℝ)) := by
    simpa only [partitionOrderMean, partitionZ, partitionWeight, F, Rat.cast_div,
      Rat.cast_natCast, cutoffThermal, cutoffBoltzmann] using h
  exact (cutoff_thermal_to_geometric hD f (fun _ => 0) (C := 0) le_rfl hh
    (fun δ hδ => Eventually.of_forall (fun θ => by simpa [cutoffThermal] using hδ.le))).1

theorem partition_ordinary_formulas {m K D : ℕ} {a : Fin m → ℂ} {v x : Fin m → ℚ}
    {u : Fin m → ℕ}
    (hD : 0 < D) (hu : ∀ i, v i = (u i : ℚ) / (D : ℚ))
    (hv : ∀ i, 0 < v i) (hK : 0 < K) (hx : ∀ i, 0 < x i)
    (b : ∀ H : ℚ, MeanCutoffBasis (meanOrdinaryJet (K := K) a) v x H)
    {θ : ℝ} (hθ : 0 < θ) :
    let F := meanOrder (w := x) a K v D u
    HasSum (partitionWeight F θ) ((K : ℝ) * ∏ i, (1 - partitionGeom θ (v i : ℝ))⁻¹) ∧
    HasSum (fun d => (F d : ℝ) * partitionWeight F θ d)
      (((K : ℝ) * ∏ i, (1 - partitionGeom θ (v i : ℝ))⁻¹) *
        ∑ i, (v i : ℝ) * partitionGeom θ (v i : ℝ) / (1 - partitionGeom θ (v i : ℝ))) := by
  obtain ⟨e, he⟩ := meanOrdinary_orderEquiv hD hu (fun i => (hv i).le) hK hx b
  exact ⟨partition_hasSum_weight _ v e he hv hθ, partition_hasSum_order _ v e he hv hθ⟩

theorem partition_ordinary_scaled_order {m K D : ℕ} {a : Fin m → ℂ} {v x : Fin m → ℚ}
    {u : Fin m → ℕ}
    (hD : 0 < D) (hu : ∀ i, v i = (u i : ℚ) / (D : ℚ))
    (hv : ∀ i, 0 < v i) (hK : 0 < K) (hx : ∀ i, 0 < x i)
    (b : ∀ H : ℚ, MeanCutoffBasis (meanOrdinaryJet (K := K) a) v x H) :
    Tendsto (fun θ : ℝ => θ * partitionOrderMean (meanOrder (w := x) a K v D u) θ)
      (𝓝[>] (0 : ℝ)) (𝓝 (m : ℝ)) := by
  obtain ⟨e, he⟩ := meanOrdinary_orderEquiv hD hu (fun i => (hv i).le) hK hx b
  exact partition_tendsto_scaled_order _ v e he hv hK

theorem partition_ordinary_entropy {m K D : ℕ} {a : Fin m → ℂ} {v x : Fin m → ℚ}
    {u : Fin m → ℕ}
    (hD : 0 < D) (hu : ∀ i, v i = (u i : ℚ) / (D : ℚ))
    (hv : ∀ i, 0 < v i) (hK : 0 < K) (hx : ∀ i, 0 < x i)
    (b : ∀ H : ℚ, MeanCutoffBasis (meanOrdinaryJet (K := K) a) v x H)
    {l : ℝ} (hl : 0 < l) (hvol : (∏ i, (v i : ℝ)) * l ^ m = (K : ℝ) * ∏ i, (x i : ℝ)) :
    Tendsto (fun θ : ℝ => partitionEntropy (meanOrder (w := x) a K v D u) θ +
      ∑ i, Real.log (θ * (x i : ℝ) / l)) (𝓝[>] (0 : ℝ)) (𝓝 (m : ℝ)) := by
  obtain ⟨e, he⟩ := meanOrdinary_orderEquiv hD hu (fun i => (hv i).le) hK hx b
  exact partition_tendsto_entropy_lambda _ v _ e he hv (fun i => by exact_mod_cast hx i) hK hl hvol

#print axioms partition_ordinary_formulas
#print axioms partition_ordinary_scaled_order
#print axioms partition_ordinary_entropy
#print axioms partition_lattice_summable
#print axioms partition_lattice_tendsto_order

end
end PiClose

