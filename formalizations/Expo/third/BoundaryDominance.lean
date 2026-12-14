module

public import Strassmann
public import RootExistence
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# Counting zeros from a boundary maximum

A bound on the weighted coefficients at radius `ρ` gives convergence at
each smaller radius. If the bound is attained, shrinking the radius breaks
all ties in favor of the first maximizing index. The series itself need
not converge at radius `ρ`.
-/

open Filter Topology

namespace Expo.BoundaryDominance

variable {K : Type*} [NontriviallyNormedField K] {ρ : ℝ} {a : ℕ → K} {m : ℕ}

private theorem rescale (hr : 0 < ρ) (a : ℕ → K) (r : ℝ) (j : ℕ) :
    ‖a j‖ * r ^ j = ‖a j‖ * ρ ^ j * (r / ρ) ^ j := by
  rw [mul_assoc ‖a j‖, ← mul_pow, mul_div_cancel₀ r hr.ne']

/-- Boundedness at the boundary gives weighted convergence in the interior. -/
theorem tendsto_of_bound (hr : 0 < ρ) {C : ℝ} (hb : ∀ j, ‖a j‖ * ρ ^ j ≤ C)
    (r : ℝ) (hpos : 0 < r) (hlt : r < ρ) :
    Tendsto (fun j => ‖a j‖ * r ^ j) atTop (𝓝 0) := by
  have hq := div_pos hpos hr
  have hq' := (div_lt_one hr).mpr hlt
  refine squeeze_zero (fun j => mul_nonneg (norm_nonneg _) (pow_nonneg hpos.le _))
    (g := fun j => C * (r / ρ) ^ j) ?_ ?_
  · intro j
    rw [rescale hr a r j]
    exact mul_le_mul_of_nonneg_right (hb j) (pow_nonneg hq.le j)
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul C

/-- The first boundary maximum becomes the last maximum on all sufficiently
large closed subdisks. -/
theorem dominant_near (hr : 0 < ρ)
    (hm : ∀ j, ‖a j‖ * ρ ^ j ≤ ‖a m‖ * ρ ^ m)
    (hfirst : ∀ j < m, ‖a j‖ * ρ ^ j < ‖a m‖ * ρ ^ m) (hne : a m ≠ 0) :
    ∃ r₀ < ρ, ∀ r : ℝ, r₀ < r → r < ρ → Strassmann.dominant a r m := by
  have hcont (j : ℕ) : Tendsto (fun r => ‖a j‖ * r ^ j) (𝓝 ρ) (𝓝 (‖a j‖ * ρ ^ j)) :=
    (continuousAt_pow ρ j).tendsto.const_mul _
  have hearly : ∀ᶠ r in 𝓝 ρ, ∀ j ∈ Finset.range m, ‖a j‖ * r ^ j < ‖a m‖ * r ^ m := by
    rw [eventually_all_finset]
    exact fun j hj => (hcont j).eventually_lt (hcont m) (hfirst j (Finset.mem_range.mp hj))
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hearly
  refine ⟨max 0 l, max_lt hr hl, ?_⟩
  intro r hlo hhi
  obtain ⟨hpos, hlr⟩ := max_lt_iff.mp hlo
  have hlate (j : ℕ) (hj : m < j) : ‖a j‖ * r ^ j < ‖a m‖ * r ^ m := by
    have hq := div_pos hpos hr
    have hq' := (div_lt_one hr).mpr hhi
    rw [rescale hr a r j, rescale hr a r m]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hm j) (pow_nonneg hq.le j)) ?_
    exact mul_lt_mul_of_pos_left (pow_right_strictAnti₀ hq hq' hj)
      (mul_pos (norm_pos_iff.mpr hne) (pow_pos hr m))
  refine ⟨?_, hlate⟩
  intro j
  rcases lt_trichotomy j m with hj | rfl | hj
  · exact (hsub ⟨hlr, hhi.trans hu⟩ j (Finset.mem_range.mpr hj)).le
  · exact le_rfl
  · exact (hlate j hj).le

variable [CompleteSpace K] [IsUltrametricDist K] [IsAlgClosed K]

/-- In a complete algebraically closed ultrametric field, the first nonzero
maximum of the boundary weights gives the exact open-disk zero count. -/
theorem count (hr : 0 < ρ)
    (hm : ∀ j, ‖a j‖ * ρ ^ j ≤ ‖a m‖ * ρ ^ m)
    (hfirst : ∀ j < m, ‖a j‖ * ρ ^ j < ‖a m‖ * ρ ^ m) (hne : a m ≠ 0) :
    IsGreatest (Strassmann.openCounts a ρ) m :=
  Strassmann.isGreatest_openCounts hr (tendsto_of_bound hr hm)
    (dominant_near hr hm hfirst hne)
    (fun _ hpos _ b d => RootExistence.exists_zero (a := b) (m := d) hpos)

end Expo.BoundaryDominance
