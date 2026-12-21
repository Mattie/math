module

public import LevelPositiveFinite

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Finset Filter Topology FibonacciPrimary FibonacciSort
open FibonacciSpacing.Numeric

theorem eventually_positive_capacity :
    ∀ᶠ n : ℕ in atTop, (band n true).card+gridCount n ≤ jetLength n := by
  have hG : Tendsto (fun n : ℕ => (gridCount n:ℝ)/(n:ℝ)) atTop (𝓝 (M:ℝ)) := by
    simpa [mesh,div_eq_mul_inv] using count_mesh_lim
  have hB : Tendsto (fun n : ℕ => ((band n true).card:ℝ)/(n:ℝ)) atTop (𝓝 (D:ℝ)) := by
    simpa only [ite_true] using band_card_lim true
  have hd : (D:ℝ)+(M:ℝ) < (j:ℝ) := by
    exact_mod_cast parameters.2.2.2.2.2.1
  filter_upwards [(hB.add hG).eventually_lt jetLength_lim hd,eventually_gt_atTop (0:ℕ)] with n hn hn0
  change ((band n true).card:ℝ)/(n:ℝ)+(gridCount n:ℝ)/(n:ℝ) <
    (jetLength n:ℝ)/(n:ℝ) at hn
  rw [← add_div] at hn
  have hh := (div_lt_div_iff_of_pos_right (show (0:ℝ) < n by exact_mod_cast hn0)).mp hn
  exact_mod_cast hh.le

theorem radial_diag_vanish :
    Tendsto (fun n : ℕ => (∑ i ∈ band n true, radial i)/2/(n:ℝ)^3) atTop (𝓝 0) := by
  have h := ((band_linear_lim true).mul mesh_lim).div_const 2
  simp only [mul_zero,zero_div] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change ((∑ i ∈ band n true, radial i)/(n:ℝ)^2 * mesh n)/2 =
    (∑ i ∈ band n true, radial i)/2/(n:ℝ)^3
  unfold mesh
  ring

end FibFrame.Gates
