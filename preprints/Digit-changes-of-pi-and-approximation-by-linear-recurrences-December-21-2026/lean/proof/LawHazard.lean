import LawGibbs

namespace PiClose

noncomputable section
open scoped BigOperators Topology
open Filter

namespace OrdinaryThermalData
variable {m K : ℕ} (d : OrdinaryThermalData m K)

theorem exponent_shift (α : Fin m → ℕ) (i : Fin m) (r : ℕ) :
    d.exponent (meanShift α i r) = d.exponent α + MeanExp.ofExponent (Finsupp.single i r) := by
  change Finsupp.equivFunOnFinite.symm (meanShift α i r) =
    Finsupp.equivFunOnFinite.symm α + Finsupp.single i r
  ext j
  by_cases hj : j = i
  · subst j
    simp [meanShift, add_comm]
  · simp [meanShift, Function.update_of_ne hj, Finsupp.single_eq_of_ne hj]

theorem F_increment_le (α : Fin m → ℕ) (i : Fin m) (r : ℕ) :
    (d.F (meanShift α i r) : ℝ) - d.F α ≤ (d.v i : ℝ) * r := by
  have h := meanOrder_increment_le (a := d.a) d.hD d.hu (fun i => (d.hv i).le)
    d.hK d.hx (d.exponent α) i r
  unfold F
  rw [d.exponent_shift]
  exact_mod_cast h

theorem F_increment_ge {C : ℝ}
    (hC : ∀ α, d.W α / d.c - C ≤ (d.F α : ℝ))
    (α : Fin m → ℕ) (i : Fin m) (r : ℕ) :
    (d.x i : ℝ) * r / d.c - C ≤ (d.F (meanShift α i r) : ℝ) - d.F α := by
  have hh (a : MeanExp d.x) :
      (jetWeight d.x a.exponent : ℝ) / d.c - C ≤ (meanOrder d.a K d.v d.D d.u a : ℝ) := by
    let β := Finsupp.equivFunOnFinite a.exponent
    have hE : d.exponent β = a := Finsupp.equivFunOnFinite.symm_apply_apply a.exponent
    simpa only [W, F, hE] using hC β
  unfold F
  rw [d.exponent_shift]
  exact meanOrder_increment_ge d.hD d.hu (fun i => (d.hv i).le) d.hK d.hx hh
    (d.exponent α) i r

theorem law_mass_ratio {θ : ℝ} (hθ : 0 < θ) (α β : Fin m → ℕ) :
    (d.law θ).mass β / (d.law θ).mass α =
      Real.exp (-θ * ((d.F β : ℝ) - d.F α)) := by
  rw [d.law_mass hθ, d.law_mass hθ, partitionProbability, partitionProbability]
  have hZ := partitionZ_pos d.orderEquiv d.orderEquiv_spec d.hv d.hK hθ
  rw [div_div_div_cancel_right₀ hZ.ne', partitionWeight, partitionWeight, ← Real.exp_sub]
  congr 1
  ring

theorem law_hasRatios {C θ : ℝ} (hθ : 0 < θ)
    (hC : ∀ α, d.W α / d.c - C ≤ (d.F α : ℝ)) :
    (d.law θ).HasRatios (fun i => partitionGeom θ (d.v i : ℝ))
      (fun i => partitionGeom θ ((d.x i : ℝ) / d.c)) (Real.exp (θ * C)) := by
  intro α i r
  rw [d.law_mass_ratio hθ]
  unfold partitionGeom
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  constructor
  · apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left (d.F_increment_le α i r) hθ.le
    nlinarith only [hh]
  · apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left (d.F_increment_ge hC α i r) hθ.le
    simp only [div_eq_mul_inv] at *
    nlinarith only [hh]

theorem conditional_hazard_bounds {C θ : ℝ} (hθ : 0 < θ)
    (hC : ∀ α, d.W α / d.c - C ≤ (d.F α : ℝ))
    (α : Fin m → ℕ) (i : Fin m) :
    (1 - partitionGeom θ ((d.x i : ℝ) / d.c)) / Real.exp (θ * C) ≤
      meanCondHazard (d.law θ) α i ∧
    meanCondHazard (d.law θ) α i ≤ 1 - partitionGeom θ (d.v i : ℝ) := by
  let p := meanCondHead (d.law θ) α i
  have hv : (0 : ℝ) < d.v i := by exact_mod_cast d.hv i
  have hx : (0 : ℝ) < d.x i := by exact_mod_cast d.hx i
  exact meanHazard_bounds p.pos p.summable (partitionGeom_pos _ _).le
    (partitionGeom_lt_one hθ hv) (partitionGeom_pos _ _).le
    (partitionGeom_lt_one hθ (div_pos hx d.hc)) (Real.exp_pos _)
    (fun j r => (meanCondHead_ratios (d.law_hasRatios hθ hC) α i j r).1)
    (fun j r => (meanCondHead_ratios (d.law_hasRatios hθ hC) α i j r).2)
    (α i)

theorem eventually_hazard_lt {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ α i, meanCondHazard (d.law θ) α i ≤ δ := by
  obtain ⟨C,_,hC⟩ := d.exists_degree_lower
  have hh (i : Fin m) : ∀ᶠ θ : ℝ in 𝓝[>] 0, 1 - partitionGeom θ (d.v i : ℝ) < δ := by
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub (partition_tendsto_geom (d.v i : ℝ))
    rw [sub_self] at ht
    exact ht.eventually (gt_mem_nhds hδ)
  filter_upwards [self_mem_nhdsWithin, eventually_all.2 hh] with θ hθ h
  intro α i
  exact (d.conditional_hazard_bounds hθ hC α i).2.trans (h i).le

end OrdinaryThermalData

def lawLogHazard {m : ℕ} (p : MeanLaw (Fin m → ℕ)) (l : ℝ)
    (x : Fin m → ℝ) (θ : ℝ) (α : Fin m → ℕ) (i : Fin m) : ℝ :=
  Real.log (l * meanCondHazard p α i / (θ * x i))

private theorem law_tendsto_exp_const_mul (C : ℝ) :
    Tendsto (fun θ : ℝ => Real.exp (θ * C)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h : Continuous (fun θ : ℝ => Real.exp (θ * C)) := by fun_prop
  have hh := h.continuousAt.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  change Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (0 * C))) at hh
  simpa using hh

theorem law_tendsto_log_lower {l x c : ℝ} (hl : 0 < l) (hx : 0 < x) (hc : 0 < c)
    (C : ℝ) :
    Tendsto (fun θ : ℝ =>
      Real.log (l * ((1 - partitionGeom θ (x / c)) / Real.exp (θ * C)) / (θ * x)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.log (l / c))) := by
  have ht := ((partition_tendsto_exp_ratio (div_pos hx hc)).div
    (law_tendsto_exp_const_mul C) one_ne_zero).const_mul (l / c)
  rw [div_one, mul_one] at ht
  have h := (Real.continuousAt_log (div_pos hl hc).ne').tendsto.comp ht
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hθ' : 0 < θ := hθ
  apply congrArg Real.log
  change (l / c) * (((1 - partitionGeom θ (x / c)) / (θ * (x / c))) / Real.exp (θ * C)) =
    l * ((1 - partitionGeom θ (x / c)) / Real.exp (θ * C)) / (θ * x)
  field_simp

theorem law_tendsto_log_upper {l x v : ℝ} (hl : 0 < l) (hx : 0 < x) (hv : 0 < v) :
    Tendsto (fun θ : ℝ => Real.log (l * (1 - partitionGeom θ v) / (θ * x)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.log (l * v / x))) := by
  have ht := (partition_tendsto_exp_ratio hv).const_mul (l * v / x)
  rw [mul_one] at ht
  have h := (Real.continuousAt_log (div_pos (mul_pos hl hv) hx).ne').tendsto.comp ht
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hθ' : 0 < θ := hθ
  apply congrArg Real.log
  change (l * v / x) * ((1 - partitionGeom θ v) / (θ * v)) = _
  field_simp

theorem OrdinaryThermalData.eventually_log_hazard_box {m K : ℕ} (d : OrdinaryThermalData m K)
    {l : ℝ} (hl : 0 < l) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ α i,
      Real.log (l / d.c) - η ≤ lawLogHazard (d.law θ) l (fun i => (d.x i : ℝ)) θ α i ∧
      lawLogHazard (d.law θ) l (fun i => (d.x i : ℝ)) θ α i ≤
        Real.log (l * (d.v i : ℝ) / (d.x i : ℝ)) + η := by
  obtain ⟨C,_,hC⟩ := d.exists_degree_lower
  have hx (i : Fin m) : (0 : ℝ) < d.x i := by exact_mod_cast d.hx i
  have hv (i : Fin m) : (0 : ℝ) < d.v i := by exact_mod_cast d.hv i
  have hlo (i : Fin m) := (law_tendsto_log_lower hl (hx i) d.hc C).eventually
    (lt_mem_nhds (sub_lt_self _ hη))
  have hhi (i : Fin m) := (law_tendsto_log_upper hl (hx i) (hv i)).eventually
    (gt_mem_nhds (lt_add_of_pos_right _ hη))
  filter_upwards [self_mem_nhdsWithin, eventually_all.2 hlo, eventually_all.2 hhi] with θ hθ hd hu
  intro α i
  have hp : 0 < θ := hθ
  obtain ⟨hb, ht⟩ := d.conditional_hazard_bounds hp hC α i
  have hbl : 0 < (1 - partitionGeom θ ((d.x i : ℝ) / d.c)) / Real.exp (θ * C) :=
    div_pos (sub_pos.mpr (partitionGeom_lt_one hp (div_pos (hx i) d.hc))) (Real.exp_pos _)
  have hn : 0 < θ * (d.x i : ℝ) := mul_pos hp (hx i)
  have hh₁ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb hl.le) hn.le
  have hh₂ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht hl.le) hn.le
  have hm₁ := Real.log_le_log (div_pos (mul_pos hl hbl) hn) hh₁
  have hm₂ := Real.log_le_log (div_pos (mul_pos hl (hbl.trans_le hb)) hn) hh₂
  exact ⟨(hd i).le.trans hm₁, hm₂.trans (hu i).le⟩

theorem OrdinaryThermalData.eventually_log_hazard_box_paper {m K : ℕ} (d : OrdinaryThermalData m K)
    {l Ao : ℝ} (hl : 0 < l) (hc : d.c = Real.exp Ao * l) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ α i,
      -Ao - η ≤ lawLogHazard (d.law θ) l (fun i => (d.x i : ℝ)) θ α i ∧
      lawLogHazard (d.law θ) l (fun i => (d.x i : ℝ)) θ α i ≤
        Real.log (l * ((d.v i : ℝ) / (d.x i : ℝ))) + η := by
  have hlog : Real.log (l / d.c) = -Ao := by
    rw [hc, Real.log_div hl.ne' (mul_pos (Real.exp_pos _) hl).ne',
      Real.log_mul (Real.exp_pos _).ne' hl.ne', Real.log_exp]
    ring
  simpa only [hlog, mul_div_assoc] using d.eventually_log_hazard_box hl hη

#print axioms OrdinaryThermalData.eventually_log_hazard_box_paper
#print axioms OrdinaryThermalData.tendsto_entropy

end
end PiClose

