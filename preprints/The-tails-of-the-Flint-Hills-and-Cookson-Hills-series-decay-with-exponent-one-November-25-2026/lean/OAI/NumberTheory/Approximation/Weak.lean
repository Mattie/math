-- Adapted for Lean and Mathlib 4.37.0 from OpenAI math 2c4c41bc28c6b9ea621a8ca587988cfff55c269c (Apache-2.0).
module

public import Mathlib.Analysis.AbsoluteValue.Equivalence
public import Mathlib.NumberTheory.NumberField.Basic

/-! # Weak -/

public section

namespace OAI.NumberTheory.Approximation.Weak.HodgeWeakApproximation

/-
WeakApproximation uses nontrivial, pairwise inequivalent real-valued absolute values to model
finitely many distinct places. Mathlib's abstract weak approximation theorem
gives density in the product of the corresponding `WithAbs` spaces; the
continuous dense completion maps then give the specified local completions.
The number-field hypothesis is retained from the statement specification.
-/

/-- Weak approximation for finitely many distinct places of a number field. -/
theorem weak_approximation
    (K : Type*) [Field K] [NumberField K]
    {ι : Type*} [Finite ι]
    (v : ι → AbsoluteValue K ℝ)
    (h_nontrivial : ∀ i, (v i).IsNontrivial)
    (h_distinct : Pairwise fun i j => ¬ (v i).IsEquiv (v j)) :
    DenseRange
      (fun x : K => fun i : ι => algebraMap K (v i).Completion x) := by
  let c : ((i : ι) → WithAbs (v i)) → ((i : ι) → (v i).Completion) :=
    fun x i => (x i : (v i).Completion)
  have hc : DenseRange c :=
    DenseRange.piMap (fun i =>
      (AbsoluteValue.Completion.denseRange_coe (v i) :
        DenseRange ((↑) : WithAbs (v i) → (v i).Completion)))
  have hcont : Continuous c :=
    continuous_pi (fun i =>
      (AbsoluteValue.Completion.continuous_coe (v i) :
        Continuous ((↑) : WithAbs (v i) → (v i).Completion)).comp (continuous_apply i))
  have he : (fun x : K => fun i : ι => algebraMap K (v i).Completion x) =
      c ∘ (algebraMap K ((i : ι) → WithAbs (v i))) := by
    funext x i
    exact AbsoluteValue.Completion.algebraMap_def (v i) x
  rw [he]
  exact hc.comp (AbsoluteValue.denseRange_algebraMap_pi h_nontrivial h_distinct) hcont

end OAI.NumberTheory.Approximation.Weak.HodgeWeakApproximation
