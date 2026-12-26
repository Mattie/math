import BasesOmitted

namespace PiClose

open scoped BigOperators Topology
open Filter

structure BasesOrdinaryBeta (m K : ℕ) (u : Fin m → ℚ) (c β : ℚ) : Prop where
  above : 1 / c < β
  le_u : ∀ i, β ≤ u i
  volume : ((m + 1 : ℕ) : ℚ) * K * (c * β) ^ (m + 1) < c ^ m * ∏ i, u i

structure BasesFullBeta (m K : ℕ) (u : Fin m → ℚ) (w κ c β : ℚ) : Prop
    extends BasesOrdinaryBeta m K u c β where
  full_volume : ((m + 1 : ℕ) : ℚ) ^ 2 * K * (w / κ) * (c * β) ^ (m + 1) <
    c ^ (m + 1) * ∏ i, u i

private theorem bases_rat_above_of_nhds {b : ℚ} {P : ℝ → Prop}
    (h : ∀ᶠ t : ℝ in 𝓝 (b : ℝ), P t) : ∃ β : ℚ, b < β ∧ P (β : ℝ) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨β, hlow, hup⟩ := exists_rat_btwn (show (b : ℝ) < b + ε by linarith)
  refine ⟨β, by exact_mod_cast hlow, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hlow)]
  linarith

private theorem bases_eventually_beta_le {m K : ℕ} {x u : Fin m → ℚ} {c : ℚ}
    (h : ProductGap m K x u c) :
    ∀ᶠ t : ℝ in 𝓝 ((1 / c : ℚ) : ℝ), ∀ i, t ≤ (u i : ℝ) := by
  apply Filter.eventually_all.mpr
  intro i
  have hi : 1 / c < u i := (div_lt_iff₀ h.slope_pos).mpr (by simpa [mul_comm] using h.ratio i)
  exact ge_mem_nhds (show ((1 / c : ℚ) : ℝ) < (u i : ℝ) by exact_mod_cast hi)

private theorem bases_eventually_volume {m : ℕ} {c A D : ℚ}
    (hc : 0 < c) (h : A < D) :
    ∀ᶠ t : ℝ in 𝓝 ((1 / c : ℚ) : ℝ), (A : ℝ) * ((c : ℝ) * t) ^ (m + 1) < D := by
  have hcont : Continuous (fun t : ℝ => (A : ℝ) * ((c : ℝ) * t) ^ (m + 1)) :=
    continuous_const.mul ((continuous_const.mul continuous_id).pow _)
  have hlim : Tendsto (fun t : ℝ => (A : ℝ) * ((c : ℝ) * t) ^ (m + 1))
      (𝓝 ((1 / c : ℚ) : ℝ)) (𝓝 (A : ℝ)) := by
    have h' := hcont.continuousAt (x := ((1 / c : ℚ) : ℝ))
    have hce : (c : ℝ) * ((1 / c : ℚ) : ℝ) = 1 := by
      have hh : c * (1 / c) = 1 := by field_simp
      exact_mod_cast hh
    simpa only [ContinuousAt, hce, one_pow, mul_one] using h'
  exact hlim.eventually_lt_const (by exact_mod_cast h)

theorem bases_choose_ordinary_beta {m K : ℕ} {x u : Fin m → ℚ} {c : ℚ}
    (h : ProductGap m K x u c) : ∃ β : ℚ, BasesOrdinaryBeta m K u c β := by
  obtain ⟨β, hβ, hu, hv⟩ := bases_rat_above_of_nhds
    ((bases_eventually_beta_le h).and (bases_eventually_volume h.slope_pos h.volume))
  exact ⟨β, hβ, fun i => by exact_mod_cast hu i, by exact_mod_cast hv⟩

theorem bases_choose_full_beta {m K : ℕ} {x u : Fin m → ℚ} {c w κ : ℚ}
    (h : ProductGap m K x u c) (hf : ProductFullVolume m K x u w κ c) :
    ∃ β : ℚ, BasesFullBeta m K u w κ c β := by
  obtain ⟨β, hβ, hu, hv, hw⟩ := bases_rat_above_of_nhds
    ((bases_eventually_beta_le h).and ((bases_eventually_volume h.slope_pos h.volume).and
      (bases_eventually_volume h.slope_pos hf.volume)))
  exact ⟨β, ⟨hβ, fun i => by exact_mod_cast hu i, by exact_mod_cast hv⟩, by exact_mod_cast hw⟩

end PiClose

