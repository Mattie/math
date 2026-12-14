module

public import Mathlib
public import OAI.NumberTheory.Transcendence.Curves.Integrals.TraversePeriods
public import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.Li
import OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations
import OAI.NumberTheory.Transcendence.Proofs.PolynomialApproximation

public section

namespace CurvePeriodReplay

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Curves

/-- The straight-path polylog coefficient at an algebraic unit of norm at most one
is a curve period. -/
theorem pathLi_mem_periodField {ξ : ℂˣ} (h : ‖(ξ : ℂ)‖ ≤ 1) (hq : (ξ : ℂ) ∈ qbar)
    (d : ℕ) : pathLi d ξ ∈ periodField := by
  have : CurveTopo := CurveTopo.assembled
  have : IteratedComparison := IteratedComparison.assembled
  refine neg_mem (IsTraverse.mem_periodField (Tangent.traverse_straight
    (Tangent.liPole_clear ξ h)) ?_ qbar.zero_mem qbar.one_mem qbar.one_mem
    (qbar.neg_mem qbar.one_mem) _)
  intro b
  cases b
  · exact qbar.zero_mem
  · exact qbar.inv_mem hq

theorem zeta_path_period (j : ℕ) : riemannZeta (2 * j + 3) ∈ periodField := by
  have hs := hasSum_pathLi (ξ := 1) (by simp) (2 * j + 2) (by omega)
  have e : riemannZeta (2 * j + 3) = pathLi (2 * j + 2) 1 := by
    rw [show (2 : ℂ) * j + 3 = ((2 * j + 2 + 1 : ℕ) : ℂ) by push_cast; ring,
      zeta_nat_eq_tsum_of_gt_one (by omega), ← hs.tsum_eq]
    simp
  rw [e]
  exact pathLi_mem_periodField (by simp) (by simp) _

end CurvePeriodReplay
