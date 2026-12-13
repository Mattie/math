module

public import LambertGap.Cutoff
public import Mathlib.Tactic.Ring

@[expose] public section

namespace LambertGap.Cutoff
noncomputable section

/-- Cost of a feasible active-path count before minimization. -/
def pathCost (u d : ℝ) : ℝ :=
  ((u - d) ^ 2 + d ^ 2) / 2 + gap * max (u - d - split) 0

private theorem cost_le_of_left {u s d : ℝ}
    (hs : s ≤ u - split) (hslope : 2 * s ≤ u + gap)
    (hd : d ≤ s) : pathCost u s ≤ pathCost u d := by
  unfold pathCost gap split at *
  rw [max_eq_left (by linarith : 0 ≤ u - s - 1 / 1000)]
  have hm : u - d - 1 / 1000 ≤ max (u - d - 1 / 1000) 0 := le_max_left _ _
  nlinarith [sq_nonneg (d - s), mul_nonneg (sub_nonneg.mpr hslope) (sub_nonneg.mpr hd)]

private theorem cost_le_of_right {u s d : ℝ}
    (hs : u - split ≤ s) (hslope : u ≤ 2 * s)
    (hd : s ≤ d) : pathCost u s ≤ pathCost u d := by
  unfold pathCost gap split at *
  rw [max_eq_right (by linarith : u - s - 1 / 1000 ≤ 0)]
  have hm : 0 ≤ max (u - d - 1 / 1000) 0 := le_max_right _ _
  nlinarith [sq_nonneg (d - s), mul_nonneg (sub_nonneg.mpr hslope) (sub_nonneg.mpr hd)]

private theorem cost_le_of_left_center {u s d : ℝ}
    (hs : s ≤ u - split) (hslope : 2 * s = u + gap) :
    pathCost u s ≤ pathCost u d := by
  unfold pathCost gap split at *
  rw [max_eq_left (by linarith : 0 ≤ u - s - 1 / 1000)]
  have hm : u - d - 1 / 1000 ≤ max (u - d - 1 / 1000) 0 := le_max_left _ _
  nlinarith [sq_nonneg (d - s)]

private theorem cost_le_of_right_center {u s d : ℝ}
    (hs : u - split ≤ s) (hslope : 2 * s = u) :
    pathCost u s ≤ pathCost u d := by
  unfold pathCost gap split at *
  rw [max_eq_right (by linarith : u - s - 1 / 1000 ≤ 0)]
  have hm : 0 ≤ max (u - d - 1 / 1000) 0 := le_max_right _ _
  have heq := congrArg (fun x : ℝ => x * (d - s)) hslope
  nlinarith [sq_nonneg (d - s)]

private theorem cost_le_of_right_decreasing {u s d : ℝ}
    (hs : u - split ≤ s) (hslope : 2 * s ≤ u)
    (hd : d ≤ s) : pathCost u s ≤ pathCost u d := by
  unfold pathCost gap split at *
  rw [max_eq_right (by linarith : u - s - 1 / 1000 ≤ 0)]
  have hm : 0 ≤ max (u - d - 1 / 1000) 0 := le_max_right _ _
  nlinarith [sq_nonneg (d - s), mul_nonneg (sub_nonneg.mpr hslope) (sub_nonneg.mpr hd)]

theorem activePaths_nonneg {k u : ℝ} (hk : 0 ≤ k) (hu : 0 ≤ u) :
    0 ≤ activePaths k u := by
  unfold activePaths
  exact le_min hk (le_min hu (le_max_of_le_left (by linarith)))

theorem activePaths_le_cap (k u : ℝ) : activePaths k u ≤ min k u := by
  unfold activePaths
  exact le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))

set_option maxHeartbeats 2000000 in
/-- The explicit active-path formula attains the constrained variational minimum. -/
theorem activePaths_minimizes {k u d : ℝ} (hk : 0 ≤ k) (hu : 0 ≤ u)
    (_hd0 : 0 ≤ d) (hdcap : d ≤ min k u) :
    pathCost u (activePaths k u) ≤ pathCost u d := by
  have hdk : d ≤ k := hdcap.trans (min_le_left _ _)
  have hdu : d ≤ u := hdcap.trans (min_le_right _ _)
  unfold activePaths
  simp only [min_def, max_def]
  split_ifs <;>
    first
    | solve | exfalso; unfold gap split at *; linarith
    | apply cost_le_of_left_center <;> unfold gap split at * <;> linarith
    | apply cost_le_of_right_center <;> unfold gap split at * <;> linarith
    | apply cost_le_of_left <;> unfold gap split at * <;> linarith
    | apply cost_le_of_right_decreasing <;> unfold gap split at * <;> linarith
    | (by_cases h : k ≤ u - split
       · apply cost_le_of_left <;> unfold gap split at * <;> linarith
       · apply cost_le_of_right_decreasing <;> unfold gap split at * <;> linarith)
    | (by_cases h : d ≤ u - split
       · apply cost_le_of_left <;> unfold gap split at * <;> linarith
       · apply cost_le_of_right <;> unfold gap split at * <;> linarith)

/-- The integrand used in the origin computation is the feasible minimum. -/
theorem originCost_is_minimum {k u : ℝ} (hk : 0 ≤ k) (hu : 0 ≤ u) :
    ∃ s ∈ Set.Icc 0 (min k u), originCost k u = pathCost u s ∧
      ∀ d ∈ Set.Icc 0 (min k u), originCost k u ≤ pathCost u d := by
  refine ⟨activePaths k u, ⟨activePaths_nonneg hk hu, activePaths_le_cap k u⟩, rfl, ?_⟩
  intro d hd
  exact activePaths_minimizes hk hu hd.1 hd.2

end
end LambertGap.Cutoff
