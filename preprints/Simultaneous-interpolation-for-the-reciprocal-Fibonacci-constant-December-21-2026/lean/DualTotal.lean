module

public import DualAggregate
public import StarDualGate

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Finset Filter Topology FibonacciPrimary FibonacciSort
open FibonacciSpacing.Numeric

def dualDepthCost {n : ℕ} (i : RootIndex n) (a : ℕ) : ℝ :=
  (a:ℝ)*radial i + starPrice i + (jetLength n:ℝ)*starMoment 1 i

theorem starDualCost_eq {n : ℕ} (i : RootIndex n) (a : ℕ) :
    starDualCost i a = 289*(radial i)^2/4 - dualDepthCost i a := by
  unfold starDualCost gateCost dualDepthCost
  ring

theorem dual_positive_aggregate (h : StarWide) (hs : DualSampleBound) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (t : RootIndex n → ℕ) (Q : Fin (gridCount n) → Bool)
      (a : Fin (gridCount n) → ℕ),
      (∀ i ∈ band n true, t i ≤ jetLength n) →
      (∀ i ∈ band n true, ∀ k ∈ band n true, starTag i = starTag k → t i < jetLength n → t i=t k → i=k) →
      (∀ i, a i ≤ jetLength n) →
      (∀ i k, Q i=Q k → a i < jetLength n → a i=a k → i=k) →
      (∀ i ∈ band n true, ∀ k, Q k=starTag i → t i < jetLength n → t i ≠ a k) →
      ((∑ k, rawSampleScore n k (Q k) (a k))-(∑ i ∈ band n true,dualDepthCost i (t i))+
        (∑ i ∈ band n true, ∑ k ∈ band n true, min (radial i) (radial k))/2)/(n:ℝ)^3 ≤
      (M:ℝ)*(-(E:ℝ)-(j:ℝ)+(L:ℝ))-(T:ℝ)-(T₁:ℝ)-dualLimit+ε := by
  have hl := (dualSaving_limit h).eventually (lt_mem_nhds (by linarith :
    dualLimit-ε/2 < dualLimit))
  filter_upwards [dual_aggregate hs (half_pos hε),hl] with
    n hA hT t Q a ht htD ha haD hCross
  have hh := hA t Q a ht htD ha haD hCross
  refine le_trans ?_ (sub_le_sub hh hT.le |>.trans (by linarith))
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold dualDepthCost dualSaving mixedMin
  rw [starTag_true_min,dualMoment_false]
  simp only [sum_add_distrib,← mul_sum]
  linarith only [starMin_lower h n]

theorem star_sample_bound : DualSampleBound := by
  intro ε hε
  have hw : dualWeight = (Wred:ℝ) := by
    unfold dualWeight Wred
    push_cast
    ring
  simpa only [hw] using verified_sample_cost hε

theorem star_wide : StarWide := by
  intro m hm
  cases m <;> simp [FibonacciMass.Mode.positive] at hm <;> norm_num [FibonacciMass.Mode.cutoff,
    FibonacciSpacing.Numeric.a,FibonacciSpacing.Numeric.b,FibonacciSpacing.Numeric.u,
    FibonacciSpacing.Numeric.z,FibonacciSpacing.Numeric.i]

end FibFrame.Gates
