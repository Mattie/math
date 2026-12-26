import OrdinaryTrial
import ResidualOrdinary

namespace PiClose
open Real Filter
open scoped Topology BigOperators

/-- Initial greedy mean bound from the paper's Gibbs identity and trial columns. -/
theorem ordinary_initial_of_hazard_moment {Ω : Type*} {m : ℕ} {t : ℝ}
    (h : OrdinaryRegular (m : ℝ) t) {r : Fin m → ℂ}
    {X v : Fin m → ℚ} {κ : ℚ}
    (lat : OrdinaryCutoffLattice v κ)
    (hv : ∀ i, 0 < v i) (hX : ∀ i, 0 < X i) (hκ : 0 < κ)
    (bo : ∀ T : ℚ, MeanCutoffBasis (meanOrdinaryJet (K := ordinaryK m t) r) v X T)
    (b : ∀ T : ℚ, MeanCutoffBasis (meanFullJet (K := ordinaryK m t) r)
      (Fin.cases κ v) (Fin.cases κ X) T)
    (ho : MeanInterpolation (meanOrdinaryJet (K := ordinaryK m t) r) v X (ordinaryAllowanceO m t))
    (p : ℝ → Ω → ℝ) (L : ℝ → Ω → Fin m → ℝ)
    (hp : ∀ᶠ θ : ℝ in 𝓝[>] (0 : ℝ),
      (∀ a, 0 ≤ p θ a) ∧ Summable (p θ) ∧ (∑' a, p θ a) = 1)
    (hbox : ∀ δ : ℝ, 0 < δ → ∀ᶠ θ : ℝ in 𝓝[>] (0 : ℝ),
      ∀ a i, -(3 * log ((m : ℝ) + 1) / m) - δ ≤ L θ a i ∧
        L θ a i ≤ log (ordinaryLambdaO m t * ordinaryU m t) + δ)
    (hcenter : Tendsto (fun θ => ∑ i, hazardExpectation (p θ) (fun a => L θ a i))
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    let f := meanOrderIndex (w := X) r (ordinaryK m t) v lat.D lat.u
    let W := fun d : MeanExp X => (jetWeight X d.exponent : ℝ)
    Tendsto (fun θ => θ * cutoffThermal f W lat.D θ -
        ordinaryLambdaO m t * ((m : ℝ) + m * hazardResidualMean (p θ) (L θ)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) →
    (∀ T : ℚ,
      letI : Fintype (JetRows (ordinaryK m t) (Fin.cases κ v) T) :=
        meanJetRowsFintype _ (Fin.cases hκ hv) T
      (∑ i ∈ (b T).columns, jetWeight (Fin.cases κ X) i.exponent) ≤
        ∑ i ∈ meanTrialFinset bo κ T, jetWeight (Fin.cases κ X) i.exponent) →
    ∃ Eo : ℝ, 0 ≤ Eo ∧
      Eo ≤ exp 1 * (3 * log ((m : ℝ) + 1) / m) *
        max (3 * log ((m : ℝ) + 1) / m) |log (ordinaryLambdaO m t * ordinaryU m t)| ∧
      ∃ H : ℕ → ℚ, Tendsto (fun j => (H j : ℝ)) atTop atTop ∧
        ∀ η > 0, ∀ᶠ j in atTop, meanDegree (b (H j)) ≤ ordinaryInitialMeanLimit m t Eo + η := by
  dsimp only
  intro hMoment htrial
  let f := meanOrderIndex (w := X) r (ordinaryK m t) v lat.D lat.u
  let W := fun d : MeanExp X => (jetWeight X d.exponent : ℝ)
  obtain ⟨Eo, hE₀, hE, hcost⟩ := ordinary_hazard_moment h p L
    (fun θ => θ * cutoffThermal f W lat.D θ) hp hbox hcenter hMoment
  let C := (m : ℝ) * ordinaryLambdaO m t * (1 + Eo)
  have hLam : 0 < ordinaryLambdaO m t := Real.exp_pos _
  have hC : 0 ≤ C := by positivity
  have hc : 0 < ordinaryAllowanceO m t := mul_pos (Real.exp_pos _) hLam
  have hTr (n : ℕ) : cutoffDen f lat.k n * meanDegree (b ((n : ℚ) / lat.D)) ≤
      cutoffCost f (fun i => (lat.D : ℝ) * W i) lat.k n :=
    ordinary_lattice_trial_bound lat h.K_pos hv hX hκ bo b n (htrial _)
  obtain ⟨H, hH, hG⟩ := ordinary_initial_sequence_of_lattice lat h.K_pos hv hX bo b
    hc ho hC hcost hTr
  exact ⟨Eo, hE₀, hE, H, hH, hG⟩

#print axioms ordinary_initial_of_hazard_moment

end PiClose
