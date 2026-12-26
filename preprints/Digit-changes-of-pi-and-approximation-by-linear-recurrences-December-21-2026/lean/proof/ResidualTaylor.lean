import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace PiClose
open Real Set

noncomputable def hazardTaylorResidual (z : ℝ) : ℝ := z - 1 + exp (-z)

theorem hazardTaylorResidual_nonneg (z : ℝ) : 0 ≤ hazardTaylorResidual z := by
  unfold hazardTaylorResidual
  linarith [Real.add_one_le_exp (-z)]

/-- Quadratic Taylor bound, with the sharp factor one half on the bounded interval. -/
theorem hazardTaylorResidual_le {B z : ℝ} (hz : |z| ≤ B) :
    hazardTaylorResidual z ≤ exp B / 2 * z^2 := by
  let f : ℝ → ℝ := fun y => (exp B / 2) * y^2 - exp y + 1 + y
  let g : ℝ → ℝ := fun y => exp B * y - exp y + 1
  have hf (y : ℝ) : HasDerivAt f (g y) y := by
    have h := ((((hasDerivAt_id y).pow 2).const_mul (exp B / 2)).sub
      (Real.hasDerivAt_exp y)).add_const 1 |>.add (hasDerivAt_id y)
    convert h using 1
    · ext w
      rfl
    · dsimp [g, id]
      ring
  have hg (y : ℝ) : HasDerivAt g (exp B - exp y) y := by
    have hh := (((hasDerivAt_id y).const_mul (exp B)).sub (Real.hasDerivAt_exp y)).add_const 1
    simpa [g, id] using hh
  have hfm : Differentiable ℝ f := fun y => (hf y).differentiableAt
  have hgm : Differentiable ℝ g := fun y => (hg y).differentiableAt
  have hgmono : MonotoneOn g (Icc (-B) B) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hgm.continuous.continuousOn hgm.differentiableOn
    intro y hy
    rw [(hg y).deriv]
    exact sub_nonneg.mpr (Real.exp_le_exp.mpr ((interior_subset hy).2))
  have hB : 0 ≤ B := (abs_nonneg z).trans hz
  have hzero : (0 : ℝ) ∈ Icc (-B) B := ⟨by linarith, hB⟩
  have hg₀ : g 0 = 0 := by simp [g]
  have hpos : MonotoneOn f (Icc 0 B) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hfm.continuous.continuousOn hfm.differentiableOn
    intro y hy
    rw [(hf y).deriv, ← hg₀]
    have hy' := interior_subset hy
    exact hgmono hzero ⟨hzero.1.trans hy'.1, hy'.2⟩ hy'.1
  have hneg : AntitoneOn f (Icc (-B) 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hfm.continuous.continuousOn hfm.differentiableOn
    intro y hy
    rw [(hf y).deriv, ← hg₀]
    have hy' := interior_subset hy
    exact hgmono ⟨hy'.1, hy'.2.trans hB⟩ hzero hy'.2
  have hz' : -B ≤ -z ∧ -z ≤ B := abs_le.mp (by simpa only [abs_neg] using hz)
  have hval : f 0 ≤ f (-z) := by
    rcases le_total 0 (-z) with h | h
    · exact hpos ⟨le_rfl, hB⟩ ⟨h, hz'.2⟩ h
    · exact hneg ⟨hz'.1, h⟩ ⟨hzero.1, le_rfl⟩ h
  simpa [f, hazardTaylorResidual, sub_eq_add_neg] using
    (show z - 1 + exp (-z) ≤ exp B / 2 * z^2 by
      have h₀ : f 0 = 0 := by simp [f]
      rw [h₀] at hval
      dsimp [f] at hval
      nlinarith)

end PiClose
