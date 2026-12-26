import LawHazard
import MeanJointMoments

namespace PiClose

noncomputable section
open scoped BigOperators Topology
open Filter

namespace OrdinaryThermalData
variable {m K : ℕ} (d : OrdinaryThermalData m K)

theorem law_expect_W_eq_cutoffThermal {θ : ℝ} (hθ : 0 < θ) :
    (d.law θ).expect d.W =
      cutoffThermal (meanOrderIndex (w := d.x) d.a K d.v d.D d.u)
        (fun e => (jetWeight d.x e.exponent : ℝ)) d.D θ := by
  let e : (Fin m → ℕ) ≃ MeanExp d.x := Finsupp.equivFunOnFinite.symm
  let f := meanOrderIndex (w := d.x) d.a K d.v d.D d.u
  let W := fun e : MeanExp d.x => (jetWeight d.x e.exponent : ℝ)
  let p := fun a => cutoffBoltzmann f d.D θ a
  have hW (α : Fin m → ℕ) : d.W α = W (e α) := rfl
  have hp (α : Fin m → ℕ) : partitionWeight d.F θ α = p (e α) := by
    simp only [partitionWeight, F, meanOrder, Rat.cast_div, Rat.cast_natCast,
      cutoffBoltzmann, p, f]
    rfl
  rw [d.law_expect_W hθ, partitionZ]
  simp_rw [hW, hp]
  rw [e.tsum_eq (fun a => W a * p a), e.tsum_eq p]
  rfl


theorem law_inverse_hazard_identity {θ : ℝ} (hθ : 0 < θ) (i : Fin m) :
    (d.law θ).Integrable (fun α => (meanCondHazard (d.law θ) α i)⁻¹) ∧
    (d.law θ).Integrable (fun α => (α i : ℝ)) ∧
    (d.law θ).expect (fun α => (meanCondHazard (d.law θ) α i)⁻¹) =
      1 + (d.law θ).expect (fun α => (α i : ℝ)) := by
  obtain ⟨C,_,hC⟩ := d.exists_degree_lower
  have hv : (0 : ℝ) < d.v i := by exact_mod_cast d.hv i
  have hx : (0 : ℝ) < d.x i := by exact_mod_cast d.hx i
  exact meanCondHazard_inverseExpectation (d.law_hasRatios hθ hC) i
    (partitionGeom_pos _ _).le (partitionGeom_lt_one hθ hv)
    (partitionGeom_pos _ _).le (partitionGeom_lt_one hθ (div_pos hx d.hc))
    (Real.exp_pos _)

theorem law_log_hazard_integrable {θ l : ℝ} (hθ : 0 < θ) (hl : 0 < l) (i : Fin m) :
    (d.law θ).Integrable (fun α => lawLogHazard (d.law θ) l (fun j => (d.x j : ℝ)) θ α i) := by
  obtain ⟨C,_,hC⟩ := d.exists_degree_lower
  have hx : (0 : ℝ) < d.x i := by exact_mod_cast d.hx i
  let b := (1 - partitionGeom θ ((d.x i : ℝ) / d.c)) / Real.exp (θ * C)
  let B := 1 - partitionGeom θ (d.v i : ℝ)
  let lo := Real.log (l * b / (θ * (d.x i : ℝ)))
  let hi := Real.log (l * B / (θ * (d.x i : ℝ)))
  have hb : 0 < b :=
    div_pos (sub_pos.mpr (partitionGeom_lt_one hθ (div_pos hx d.hc))) (Real.exp_pos _)
  have hp : 0 < θ * (d.x i : ℝ) := mul_pos hθ hx
  apply (d.law θ).integrable_of_bound (C := max |lo| |hi|)
  intro α
  obtain ⟨hlo,hhi⟩ := d.conditional_hazard_bounds hθ hC α i
  have hm₁ := Real.log_le_log (div_pos (mul_pos hl hb) hp)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlo hl.le) hp.le)
  have hm₂ := Real.log_le_log (div_pos (mul_pos hl (hb.trans_le hlo)) hp)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhi hl.le) hp.le)
  change lo ≤ lawLogHazard (d.law θ) l (fun j => (d.x j : ℝ)) θ α i at hm₁
  change lawLogHazard (d.law θ) l (fun j => (d.x j : ℝ)) θ α i ≤ hi at hm₂
  exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le lo).trans hm₁),
    hm₂.trans ((le_abs_self hi).trans (le_max_right _ _))⟩

theorem law_expect_exp_neg_log_hazard {θ l : ℝ} (hθ : 0 < θ) (hl : 0 < l) (i : Fin m) :
    let L := lawLogHazard (d.law θ) l (fun j => (d.x j : ℝ)) θ
    (d.law θ).Integrable (fun α => Real.exp (-L α i)) ∧
      (d.law θ).expect (fun α => Real.exp (-L α i)) =
        (θ * (d.x i : ℝ) / l) * (1 + (d.law θ).expect (fun α => (α i : ℝ))) := by
  dsimp only
  obtain ⟨hI,_,hE⟩ := d.law_inverse_hazard_identity hθ i
  have hx : (0 : ℝ) < d.x i := by exact_mod_cast d.hx i
  have he (α : Fin m → ℕ) :
      Real.exp (-lawLogHazard (d.law θ) l (fun j => (d.x j : ℝ)) θ α i) =
        (θ * (d.x i : ℝ) / l) * (meanCondHazard (d.law θ) α i)⁻¹ := by
    have hh := meanCondHazard_pos (d.law θ) α i
    rw [lawLogHazard, Real.exp_neg, Real.exp_log (by positivity), inv_div,
      div_eq_mul_inv, mul_inv, ← mul_assoc]
    rfl
  simp_rw [he]
  constructor
  · exact (hI.mul_left (θ * (d.x i : ℝ) / l)).congr (fun α => mul_left_comm _ _ _)
  · rw [MeanLaw.expect_mul_left, hE]

theorem law_scaled_W_exp_hazards {θ l : ℝ} (hθ : 0 < θ) (hl : 0 < l) :
    let L := lawLogHazard (d.law θ) l (fun j => (d.x j : ℝ)) θ
    θ * (d.law θ).expect d.W =
      l * (∑ i, (d.law θ).expect (fun α => Real.exp (-L α i))) -
        θ * (∑ i, (d.x i : ℝ)) := by
  dsimp only
  have hpoint (α : Fin m → ℕ) : d.W α = ∑ i, (d.x i : ℝ) * (α i : ℝ) := by
    unfold W jetWeight
    push_cast
    rfl
  have hI (i : Fin m) : (d.law θ).Integrable (fun α => (d.x i : ℝ) * (α i : ℝ)) :=
    (((d.law_inverse_hazard_identity hθ i).2.1).mul_left (d.x i : ℝ)).congr
      (fun α => mul_left_comm _ _ _)
  have hex : (d.law θ).expect d.W =
      ∑ i, (d.x i : ℝ) * (d.law θ).expect (fun α => (α i : ℝ)) := by
    have hEq : d.W = fun α => ∑ i, (d.x i : ℝ) * (α i : ℝ) := funext hpoint
    rw [hEq, MeanLaw.expect_sum hI]
    simp only [MeanLaw.expect_mul_left]
  rw [hex]
  simp_rw [(d.law_expect_exp_neg_log_hazard hθ hl _).2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  field_simp
  ring

def lawResidual (θ l : ℝ) : ℝ :=
  (∑ i, (d.law θ).expect (fun α =>
    let L := lawLogHazard (d.law θ) l (fun j => (d.x j : ℝ)) θ α i
    L - 1 + Real.exp (-L))) / (m : ℝ)

theorem law_residual_identity (hm : 0 < m) {θ l : ℝ} (hθ : 0 < θ) (hl : 0 < l) :
    let L := lawLogHazard (d.law θ) l (fun j => (d.x j : ℝ)) θ
    θ * (d.law θ).expect d.W - l * ((m : ℝ) + (m : ℝ) * d.lawResidual θ l) =
      -l * (∑ i, (d.law θ).expect (fun α => L α i)) - θ * (∑ i, (d.x i : ℝ)) := by
  dsimp only
  let p := d.law θ
  let L := lawLogHazard p l (fun j => (d.x j : ℝ)) θ
  have hr (i : Fin m) :
      p.expect (fun α => L α i - 1 + Real.exp (-L α i)) =
        p.expect (fun α => L α i) - 1 + p.expect (fun α => Real.exp (-L α i)) := by
    have ha := d.law_log_hazard_integrable hθ hl i
    have hb := (d.law_expect_exp_neg_log_hazard hθ hl i).1
    rw [MeanLaw.expect_add (MeanLaw.integrable_sub ha (p.integrable_const 1)) hb,
      MeanLaw.expect_sub ha (p.integrable_const 1), p.expect_const]
  rw [d.law_scaled_W_exp_hazards hθ hl]
  unfold lawResidual
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [mul_div_cancel₀ _ hm']
  dsimp only [p, L] at hr
  simp only [hr, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

theorem law_tendsto_residual_error (hm : 0 < m) {l : ℝ} (hl : 0 < l)
    (hcenter : Tendsto (fun θ : ℝ => ∑ i, (d.law θ).expect (fun α =>
      lawLogHazard (d.law θ) l (fun j => (d.x j : ℝ)) θ α i)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun θ : ℝ =>
      θ * (d.law θ).expect d.W - l * ((m : ℝ) + (m : ℝ) * d.lawResidual θ l))
      (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun θ : ℝ => θ) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr inf_le_left
  have h := (hcenter.const_mul (-l)).sub (hid.mul_const (∑ i, (d.x i : ℝ)))
  simp only [mul_zero, zero_mul, sub_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  exact (d.law_residual_identity hm hθ hl).symm
end OrdinaryThermalData

#print axioms OrdinaryThermalData.law_expect_W_eq_cutoffThermal
#print axioms OrdinaryThermalData.law_inverse_hazard_identity
#print axioms OrdinaryThermalData.law_log_hazard_integrable
#print axioms OrdinaryThermalData.law_scaled_W_exp_hazards
#print axioms OrdinaryThermalData.law_tendsto_residual_error

end
end PiClose






