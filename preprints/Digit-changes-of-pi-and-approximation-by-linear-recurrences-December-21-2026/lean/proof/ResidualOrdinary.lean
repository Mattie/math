import OrdinaryMeanLimit
import ResidualMoment

namespace PiClose
open Real Filter
open scoped Topology BigOperators

/-- The §9 constant endpoint case of the Proposition 17 moment bound. -/
theorem ordinary_hazard_moment {Θ Ω : Type*} {m : ℕ} {t : ℝ} {l : Filter Θ} [l.NeBot]
    (h : OrdinaryRegular (m : ℝ) t)
    (p : Θ → Ω → ℝ) (L : Θ → Ω → Fin m → ℝ) (M : Θ → ℝ)
    (hp : ∀ᶠ θ in l, (∀ a, 0 ≤ p θ a) ∧ Summable (p θ) ∧ (∑' a, p θ a) = 1)
    (hbox : ∀ δ : ℝ, 0 < δ → ∀ᶠ θ in l,
      ∀ a i, -(3 * log ((m : ℝ) + 1) / m) - δ ≤ L θ a i ∧
        L θ a i ≤ log (ordinaryLambdaO m t * ordinaryU m t) + δ)
    (hcenter : Tendsto (fun θ => ∑ i, hazardExpectation (p θ) (fun a => L θ a i)) l (𝓝 0))
    (hMoment : Tendsto (fun θ => M θ - ordinaryLambdaO m t *
      ((m : ℝ) + m * hazardResidualMean (p θ) (L θ))) l (𝓝 0)) :
    ∃ Eo : ℝ, 0 ≤ Eo ∧
      Eo ≤ exp 1 * (3 * log ((m : ℝ) + 1) / m) *
        max (3 * log ((m : ℝ) + 1) / m) |log (ordinaryLambdaO m t * ordinaryU m t)| ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ θ in l, M θ ≤ m * ordinaryLambdaO m t * (1 + Eo) + η := by
  let A := 3 * log ((m : ℝ) + 1) / m
  let b := log (ordinaryLambdaO m t * ordinaryU m t)
  have hm : 0 < m := by exact_mod_cast h.m_pos
  have hlog := h.log_m_succ_ge_one
  have hmR := h.m_pos
  have hA : 0 ≤ A := by positivity
  have hA₁ : A ≤ 1 := by
    change 3 * log ((m : ℝ) + 1) / m ≤ 1
    linarith [h.allowance_small, h.t_le_one]
  have hb : |b| ≤ 1 := by
    change |log (ordinaryLambdaO m t * ordinaryU m t)| ≤ 1
    rw [ordinary_lambdaO_log_mul_U h, abs_of_nonneg (by positivity : 0 ≤ log (ordinaryK m t) / m)]
    linarith [h.logK_small, h.t_le_one]
  obtain ⟨Eo, hE₀, hE, hEb, _⟩ := exists_hazardResidual_upper hm p L (fun _ => b)
    hA hA₁ (fun _ => hb) hp hbox hcenter
  rw [hazardLogMax_const] at hEb
  refine ⟨Eo, hE₀, hEb, ?_⟩
  exact fun η hη => hazardMoment_eventually_le hmR (Real.exp_pos _)
    M (fun θ => hazardResidualMean (p θ) (L θ)) hMoment hE hη

#print axioms ordinary_hazard_moment

end PiClose
