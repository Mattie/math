import ResidualLimit

namespace PiClose
open Real Filter
open scoped Topology

theorem hazardLogMax_const {m : ℕ} (hm : 0 < m) (b : ℝ) :
    hazardLogMax hm (fun _ => b) = |b| :=
  le_antisymm (hazardLogMax_le hm (fun _ => le_rfl)) (hazardLog_le_max hm (fun _ => b) ⟨0, hm⟩)

/-- Transfer the residual upper bound through the ordinary mean-degree moment identity. -/
theorem hazardMoment_eventually_le {Θ : Type*} {l : Filter Θ} {m lam Eo : ℝ}
    (hm : 0 < m) (hlam : 0 < lam) (M R : Θ → ℝ)
    (hMoment : Tendsto (fun θ => M θ - lam * (m + m * R θ)) l (𝓝 0))
    (hResidual : ∀ ε : ℝ, 0 < ε → ∀ᶠ θ in l, R θ ≤ Eo + ε)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ θ in l, M θ ≤ m * lam * (1 + Eo) + η := by
  let δ := η / (2 * lam * m)
  have hδ : 0 < δ := by positivity
  have he : lam * m * δ = η / 2 := by dsimp [δ]; field_simp
  have hMoment' := hMoment.eventually (gt_mem_nhds (half_pos hη))
  filter_upwards [hMoment', hResidual δ hδ] with θ hM hR
  have hmul := mul_le_mul_of_nonneg_left hR (show 0 ≤ lam * m by positivity)
  nlinarith only [hM, hmul, he]

#print axioms hazardMoment_eventually_le

end PiClose
