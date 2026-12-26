import PartitionOrdinary

namespace PiClose

noncomputable section
open scoped BigOperators Topology
open Filter

/-- Translate the paper's geometric-mean parameter to the product used by entropy. -/
theorem partition_lambda_product {m K : ℕ} (hm : 0 < m) (hK : 0 < K)
    {x v : Fin m → ℝ} (hx : ∀ i, 0 < x i) (hv : ∀ i, 0 < v i) :
    let l := ((K : ℝ) * (∏ i, x i) / ∏ i, v i) ^ ((m : ℝ)⁻¹)
    0 < l ∧ (∏ i, v i) * l ^ m = (K : ℝ) * ∏ i, x i := by
  let C := (K : ℝ) * (∏ i, x i) / ∏ i, v i
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hx' : 0 < ∏ i, x i := Finset.prod_pos (fun i _ => hx i)
  have hv' : 0 < ∏ i, v i := Finset.prod_pos (fun i _ => hv i)
  have hc : 0 < C := div_pos (mul_pos hk hx') hv'
  change 0 < C ^ ((m : ℝ)⁻¹) ∧ _
  refine ⟨Real.rpow_pos_of_pos hc _, ?_⟩
  change (∏ i, v i) * (C ^ ((m : ℝ)⁻¹)) ^ m = _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le, inv_mul_cancel₀ hm'.ne', Real.rpow_one]
  unfold C
  field_simp

theorem partition_ordinary_lattice {m K D : ℕ} {a : Fin m → ℂ} {v x : Fin m → ℚ}
    {u : Fin m → ℕ}
    (hD : 0 < D) (hu : ∀ i, v i = (u i : ℚ) / (D : ℚ))
    (hv : ∀ i, 0 < v i) (hK : 0 < K) (hx : ∀ i, 0 < x i)
    (b : ∀ H : ℚ, MeanCutoffBasis (meanOrdinaryJet (K := K) a) v x H)
    {c : ℝ} (hc : 0 < c) (hI : MeanInterpolation (meanOrdinaryJet (K := K) a) v x c) :
    let f := meanOrderIndex (w := x) a K v D u
    let W := fun d : MeanExp x => (jetWeight x d.exponent : ℝ)
    (∀ q : ℝ, 0 < q → q < 1 →
      Summable (fun d => q ^ f d) ∧
      Summable (fun d => (f d : ℝ) * q ^ f d) ∧
      Summable (fun d => ((D : ℝ) * W d) * q ^ f d)) ∧
    Tendsto (fun q => (1-q) * cutoffMoment f (fun d => (f d : ℝ)) q)
      (𝓝[<] (1 : ℝ)) (𝓝 (m : ℝ)) := by
  obtain ⟨e, he⟩ := meanOrdinary_orderEquiv hD hu (fun i => (hv i).le) hK hx b
  change ∀ d, (meanOrderIndex a K v D u d : ℚ) / D = jetWeight v (e d).2 at he
  refine ⟨?_, partition_lattice_tendsto_order _ v e he hv hK hD⟩
  intro q hq hq'
  obtain ⟨C, _, hC⟩ := meanOrder_degree_lower (a := a) hD hu hv hK hx hc hI
  have hW (d : MeanExp x) : 0 ≤ (jetWeight x d.exponent : ℝ) := by
    exact_mod_cast Finset.sum_nonneg (fun i _ => mul_nonneg (hx i).le (Nat.cast_nonneg _))
  apply partition_lattice_summable _ v e he hv hD _ hW (c := c) (C := C) ?_ hq hq'
  intro d
  have hh := hC d
  rw [meanOrder, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at hh
  have hle := (div_le_iff₀ hc).mp (sub_le_iff_le_add.mp hh)
  exact hle.trans_eq (mul_comm _ _)

/-- Use the conditional-hazard sample type with the same ordinary order multiset. -/
theorem partition_ordinary_sample_equiv {m K D : ℕ} {a : Fin m → ℂ} {v x : Fin m → ℚ}
    {u : Fin m → ℕ}
    (hD : 0 < D) (hu : ∀ i, v i = (u i : ℚ) / (D : ℚ))
    (hv : ∀ i, 0 < v i) (hK : 0 < K) (hx : ∀ i, 0 < x i)
    (b : ∀ H : ℚ, MeanCutoffBasis (meanOrdinaryJet (K := K) a) v x H) :
    ∃ e : (Fin m → ℕ) ≃ Fin K × (Fin m →₀ ℕ),
      ∀ d : Fin m → ℕ,
        meanOrder a K v D u (MeanExp.ofExponent (w := x) (Finsupp.equivFunOnFinite.symm d)) =
          jetWeight v (e d).2 := by
  obtain ⟨e, he⟩ := meanOrdinary_orderEquiv hD hu (fun i => (hv i).le) hK hx b
  let p : (Fin m → ℕ) ≃ MeanExp x := Finsupp.equivFunOnFinite.symm
  exact ⟨p.trans e, fun d => he (p d)⟩

#print axioms partition_ordinary_sample_equiv
#print axioms partition_lambda_product
#print axioms partition_ordinary_lattice

end
end PiClose



