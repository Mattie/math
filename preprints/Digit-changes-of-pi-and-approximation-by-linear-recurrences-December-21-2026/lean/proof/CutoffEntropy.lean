import CutoffLaw
import ResidualMoment

open Filter Real Finset
open scoped Topology

namespace PiClose.Run

noncomputable section

variable {a d D : ℝ} {r : Run a d D}

theorem growthLambdaOrd_volume (r : Run a d D) (hm : 0 < r.m) (hK : 0 < r.W.K) :
    (∏ i, (r.growthV i : ℝ)) * r.growthLambdaOrd ^ r.m =
      r.K * ∏ i, (r.W.xCast i : ℝ) := by
  have hM := r.M_pos hm
  have hk : 0 < r.K := Nat.cast_pos.2 hK
  have hu : (r.W.U : ℝ) = exp r.S := r.W.U_real
  have hv : (∏ i, (r.growthV i : ℝ)) = (r.W.U : ℝ) * ∏ i, (r.W.xCast i : ℝ) := by
    simp only [growthV, Rat.cast_mul, prod_mul_distrib, MixedWeights.U, Rat.cast_prod]
  rw [hv, growthLambdaOrd, ← exp_nat_mul, growthL]
  change _ * exp (r.M * ((log r.K - r.S) / r.M)) = _
  rw [mul_div_cancel₀ _ hM.ne', hu, sub_eq_add_neg, exp_add, exp_log hk, exp_neg]
  field_simp

theorem CutoffLattice.exists_entropy_cost (lat : r.CutoffLattice) (hI : r.GrowthInterpolation)
    {ε : ℝ} (hε1 : ε ≤ 1) (hAo0 : 0 ≤ r.growthAo) (hAo : r.growthAo ≤ ε)
    (hBi : ∀ i, |r.growthBi i| ≤ ε)
    (hcenter : Tendsto (fun θ : ℝ => ∑ i, ((lat.thermal hI).law θ).expect (fun α =>
      lawLogHazard ((lat.thermal hI).law θ) r.growthLambdaOrd
        (fun j => ((lat.thermal hI).x j : ℝ)) θ α i)) (𝓝[>] 0) (𝓝 0)) :
    ∃ E : ℝ, 0 ≤ E ∧ E ≤ exp 1 * r.growthAo * ε ∧
      ∀ δ > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0,
        θ * ((lat.thermal hI).law θ).expect (lat.thermal hI).W ≤ r.cutoffEntropyCost E + δ := by
  classical
  let t := lat.thermal hI
  let p (θ : ℝ) := t.law θ
  let L (θ : ℝ) (α : Fin r.m → ℕ) (i : Fin r.m) :=
    lawLogHazard (p θ) r.growthLambdaOrd (fun j => (t.x j : ℝ)) θ α i
  have hl : 0 < r.growthLambdaOrd := exp_pos _
  have hp : ∀ᶠ θ : ℝ in 𝓝[>] 0,
      (∀ α, 0 ≤ (p θ).mass α) ∧ Summable (p θ).mass ∧ (∑' α, (p θ).mass α) = 1 :=
    Eventually.of_forall fun θ => ⟨fun α => ((p θ).pos α).le, (p θ).summable, (p θ).total⟩
  have heq (i : Fin r.m) : (t.v i : ℝ)/(t.x i : ℝ) = (r.W.u i : ℝ) := by
    change ((r.W.u i * r.W.xCast i : ℚ) : ℝ)/(r.W.xCast i : ℝ) = _
    rw [Rat.cast_mul, mul_div_cancel_right₀ _ (by exact_mod_cast (r.W.xCast_pos i).ne')]
  have hb : ∀ δ > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ α i,
      -r.growthAo-δ ≤ L θ α i ∧ L θ α i ≤ r.growthBi i + δ := by
    intro δ hδ
    have hc : t.c = exp r.growthAo * r.growthLambdaOrd := r.growth_cOrd
    filter_upwards [t.eventually_log_hazard_box_paper hl hc hδ] with θ hh α i
    simpa only [heq, growthBi, L, p] using hh α i
  obtain ⟨E, hE, hres, hcap, _⟩ := exists_hazardResidual_upper hI.m_pos
    (fun θ α => (p θ).mass α) L r.growthBi hAo0 (hAo.trans hε1)
    (fun i => (hBi i).trans hε1) hp hb hcenter
  have hsmall : E ≤ exp 1 * r.growthAo * ε :=
    hcap.trans (mul_le_mul_of_nonneg_left
      (max_le hAo (hazardLogMax_le hI.m_pos hBi)) (mul_nonneg (exp_nonneg _) hAo0))
  refine ⟨E, hE, hsmall, fun δ hδ => ?_⟩
  have hM := t.law_tendsto_residual_error hI.m_pos hl hcenter
  exact hazardMoment_eventually_le (r.M_pos hI.m_pos) hl
    (fun θ => θ*(p θ).expect t.W) (fun θ => t.lawResidual θ r.growthLambdaOrd) hM hres hδ

end

end PiClose.Run

#print axioms PiClose.Run.CutoffLattice.exists_entropy_cost
