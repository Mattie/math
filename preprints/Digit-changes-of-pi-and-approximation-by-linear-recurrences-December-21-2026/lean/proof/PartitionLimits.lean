import PartitionFunction
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace PiClose

noncomputable section
open scoped BigOperators Topology
open Filter

theorem partition_tendsto_exp_ratio {v : ℝ} (hv : 0 < v) :
    Tendsto (fun θ : ℝ => (1 - partitionGeom θ v) / (θ * v))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h : HasDerivAt (fun θ : ℝ => 1 - partitionGeom θ v) v 0 := by
    unfold partitionGeom
    have h₁ := ((hasDerivAt_id (0 : ℝ)).neg.mul_const v).exp
    simpa using h₁.const_sub 1
  have h₁ := h.tendsto_slope.mono_left
    (nhdsWithin_mono (0 : ℝ) (fun _ hx => ne_of_gt hx))
  have h₂ := h₁.div_const v
  rw [div_self hv.ne'] at h₂
  apply h₂.congr'
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  simp only [slope, vsub_eq_sub, sub_zero, smul_eq_mul, partitionGeom, neg_zero, zero_mul,
    Real.exp_zero, sub_self]
  ring

theorem partition_tendsto_geom (v : ℝ) :
    Tendsto (fun θ : ℝ => partitionGeom θ v) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h : Continuous (fun θ : ℝ => partitionGeom θ v) := by unfold partitionGeom; fun_prop
  have hh := h.continuousAt.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  change Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 (partitionGeom 0 v)) at hh
  simpa [partitionGeom] using hh

theorem partition_tendsto_geom_moment {v : ℝ} (hv : 0 < v) :
    Tendsto (fun θ : ℝ => θ * (v * partitionGeom θ v / (1 - partitionGeom θ v)))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h := (partition_tendsto_geom v).div (partition_tendsto_exp_ratio hv) one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hp : 0 < θ := hθ
  have hn := (sub_pos.mpr (partitionGeom_lt_one hp hv)).ne'
  change partitionGeom θ v / ((1 - partitionGeom θ v) / (θ * v)) = _
  field_simp

theorem partition_tendsto_scaled_order {A : Type} {n K : ℕ}
    (F : A → ℚ) (v : Fin n → ℚ) (e : A ≃ Fin K × (Fin n →₀ ℕ))
    (he : ∀ a, F a = jetWeight v (e a).2) (hv : ∀ i, 0 < v i) (hK : 0 < K) :
    Tendsto (fun θ : ℝ => θ * partitionOrderMean F θ) (𝓝[>] (0 : ℝ)) (𝓝 (n : ℝ)) := by
  have h := tendsto_finsetSum (Finset.univ : Finset (Fin n))
    (fun i _ => partition_tendsto_geom_moment (show (0 : ℝ) < v i by exact_mod_cast hv i))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  rw [partitionOrderMean_eq F v e he hv hK hθ, Finset.mul_sum]

def partitionProbability {A : Type} (F : A → ℚ) (θ : ℝ) (a : A) : ℝ :=
  partitionWeight F θ a / partitionZ F θ

def partitionEntropy {A : Type} (F : A → ℚ) (θ : ℝ) : ℝ :=
  ∑' a, -Real.log (partitionProbability F θ a) * partitionProbability F θ a

theorem partition_hasSum_probability {A : Type} {F : A → ℚ} {θ : ℝ}
    (hs : Summable (partitionWeight F θ)) (hZ : 0 < partitionZ F θ) :
    HasSum (partitionProbability F θ) 1 := by
  have hh := hs.hasSum.div_const (partitionZ F θ)
  change HasSum (partitionProbability F θ) (partitionZ F θ / partitionZ F θ) at hh
  rwa [div_self hZ.ne'] at hh

theorem partition_hasSum_entropy {A : Type} {F : A → ℚ} {θ : ℝ}
    (hs : Summable (partitionWeight F θ))
    (hF : Summable (fun a => (F a : ℝ) * partitionWeight F θ a))
    (hZ : 0 < partitionZ F θ) :
    HasSum (fun a => -Real.log (partitionProbability F θ a) * partitionProbability F θ a)
      (Real.log (partitionZ F θ) + θ * partitionOrderMean F θ) := by
  have hp := (partition_hasSum_probability hs hZ).mul_left (Real.log (partitionZ F θ))
  have hF' := (hF.hasSum.div_const (partitionZ F θ)).mul_left θ
  have hh := hp.add hF'
  rw [mul_one] at hh
  apply hh.congr_fun
  intro a
  unfold partitionProbability partitionWeight
  rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  ring

theorem partition_logZ_centered_eq {A : Type} {n K : ℕ} {F : A → ℚ} {v : Fin n → ℚ}
    (e : A ≃ Fin K × (Fin n →₀ ℕ)) (he : ∀ a, F a = jetWeight v (e a).2)
    (hv : ∀ i, 0 < v i) (hK : 0 < K) {θ : ℝ} (hθ : 0 < θ) :
    Real.log (partitionZ F θ) + (∑ i, Real.log (θ * (v i : ℝ))) - Real.log K =
      -(∑ i, Real.log ((1 - partitionGeom θ (v i : ℝ)) / (θ * (v i : ℝ)))) := by
  have hv' (i : Fin n) : (0 : ℝ) < v i := by exact_mod_cast hv i
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hp (i : Fin n) : 0 < 1 - partitionGeom θ (v i : ℝ) :=
    sub_pos.mpr (partitionGeom_lt_one hθ (hv' i))
  unfold partitionZ
  rw [(partition_hasSum_weight F v e he hv hθ).tsum_eq,
    Real.log_mul hK'.ne' (Finset.prod_pos (fun i _ => inv_pos.mpr (hp i))).ne']
  rw [Real.log_prod (fun i _ => (inv_pos.mpr (hp i)).ne')]
  simp_rw [Real.log_inv, Finset.sum_neg_distrib,
    Real.log_div (hp _).ne' (mul_pos hθ (hv' _)).ne', Finset.sum_sub_distrib]
  ring

theorem partition_tendsto_entropy {A : Type} {n K : ℕ}
    (F : A → ℚ) (v : Fin n → ℚ) (e : A ≃ Fin K × (Fin n →₀ ℕ))
    (he : ∀ a, F a = jetWeight v (e a).2) (hv : ∀ i, 0 < v i) (hK : 0 < K) :
    Tendsto (fun θ : ℝ =>
      partitionEntropy F θ + (∑ i, Real.log (θ * (v i : ℝ))) - Real.log K)
      (𝓝[>] (0 : ℝ)) (𝓝 (n : ℝ)) := by
  have hlog (i : Fin n) : Tendsto (fun θ : ℝ =>
      Real.log ((1 - partitionGeom θ (v i : ℝ)) / (θ * (v i : ℝ))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hh := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp
      (partition_tendsto_exp_ratio (show (0 : ℝ) < v i by exact_mod_cast hv i))
    rw [Real.log_one] at hh
    exact hh
  have hs := (tendsto_finsetSum Finset.univ (fun i _ => hlog i)).neg
  simp only [Finset.sum_const_zero, neg_zero] at hs
  have h := (partition_tendsto_scaled_order F v e he hv hK).add hs
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hz := (partition_hasSum_weight F v e he hv hθ).summable
  have ho := (partition_hasSum_order F v e he hv hθ).summable
  unfold partitionEntropy
  rw [(partition_hasSum_entropy hz ho (partitionZ_pos e he hv hK hθ)).tsum_eq,
    ← partition_logZ_centered_eq e he hv hK hθ]
  ring

end
end PiClose

