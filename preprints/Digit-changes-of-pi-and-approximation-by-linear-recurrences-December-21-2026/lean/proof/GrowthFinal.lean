import GrowthRpow

open Filter
open scoped Topology

namespace PiClose.Run

noncomputable section

variable {a d D : ℝ}

/-- A cofinal degree bound can be used directly, without choosing a new
sequence of minors. The restriction only discards other cutoffs. -/
theorem growth_minors_of_cofinal_degree {r : Run a d D} {η E : ℝ}
    (hI : r.GrowthInterpolation)
    (hdegree : r.growthDegree E < r.G η)
    (hpower : r.W.cFull r.W.w₀ / (r.M+2) < r.P)
    (hmax : r.W.cFull r.W.w₀ < 3/2)
    (b : ∀ H : ℚ, r.GrowthBasis H)
    (hG : ∃ᶠ H : ℚ in atTop, meanDegree (b H) ≤ r.growthDegree E) :
    r.Minors η := by
  let good : Set ℚ := {H | meanDegree (b H) ≤ r.growthDegree E}
  let l : Filter ℚ := atTop ⊓ 𝓟 good
  have : l.NeBot := frequently_iff_neBot.mp hG
  have hH : Tendsto (fun H : ℚ => (H : ℝ)) l atTop :=
    tendsto_ratCast_atTop_iff.mpr (show Tendsto (id : ℚ → ℚ) l atTop from inf_le_left)
  have hdegree' : ∀ δ : ℝ, 0 < δ → ∀ᶠ H in l,
      meanDegree (b H) ≤ r.growthDegree E + δ := by
    intro δ hδ
    apply eventually_inf_principal.2
    exact Eventually.of_forall fun H (hh : H ∈ good) => hh.trans (by linarith)
  exact growth_minors_of_mean_sequence hI hdegree hpower hmax id b hH hdegree'

/-- Specialize the general mean theorem once it supplies its degree sequence at
the advertised entropy estimate. The callback contains the sole missing
ordinary mean input and its transport. -/
theorem eventually_growthMinors_of_productMean
    (ha : 0 < a) (ha' : a < 1/2) (hd : 0 < d) (hD : d < D)
    (ho : OrdinaryProductInterpolation) (hf : FullProductInterpolation)
    {η : ℝ} (hη : 0 < η)
    (mean : ∀ (r : Run a d D), r.GrowthInterpolation →
      0 < (D+1)/r.t → (D+1)/r.t ≤ 1 → 0 ≤ r.growthAo →
      r.growthAo ≤ (D+1)/r.t → (∀ i, |r.growthBi i| ≤ (D+1)/r.t) →
      ∃ (E : ℝ) (b : ∀ H : ℚ, r.GrowthBasis H) (H : ℕ → ℚ),
        r.GrowthEntropyBound E ∧ Tendsto (fun j => (H j : ℝ)) atTop atTop ∧
        ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, meanDegree (b (H j)) ≤ r.growthDegree E + δ) :
    ∀ᶠ r in large a d D, r.Minors η := by
  filter_upwards [eventually_growthInterpolation ha ha' hd hD ho hf,
    eventually_growthBounds ha ha' hd hD hη,
    eventually_growthEntropyData ha ha' hd hD] with r hI hB hE
  obtain ⟨ep, e1, hAo, hAoε, hBi⟩ := hE
  obtain ⟨E, b, H, hEbound, hH, hG⟩ := mean r hI ep e1 hAo hAoε hBi
  exact growth_minors_of_mean_sequence hI (hB.2.2.2.2.1 E hEbound)
    hB.2.2.2.2.2.1 hB.2.2.2.2.2.2 H b hH hG

end

end PiClose.Run

#print axioms PiClose.Run.eventually_growthMinors_of_productMean
