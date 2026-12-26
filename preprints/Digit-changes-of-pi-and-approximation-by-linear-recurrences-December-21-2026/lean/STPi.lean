import STBridge
import OAI.NumberTheory.Transcendence.CurvePeriods.ApproximationAndSubspace
import OAI.NumberTheory.Transcendence.CurvePeriods.PolynomialApproximation

/-! Apply the integer Subspace Theorem to π. The comparison of the two definitions
of curve periods below uses the generator argument of OpenAI's
`CurvePeriods.ApproximationAndSubspace` in the direction needed here. -/

namespace BinaryRank

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.CurvePeriods

private theorem integral_eq {A : Type} [CommRing A] [Algebra qbar A]
    (c : ℝ → Sol (algebraMap qbar ℂ) A) (l : List (List (A × A))) (t : ℝ) :
    iteratedIntegral (fun s => c s) l t = Curves.wordIntegral (Curves.pullCoeff c) l t := by
  induction l generalizing t with
  | nil => rw [iteratedIntegral, Curves.wordIntegral]
  | cons ω l ih =>
    simp only [iteratedIntegral, Curves.wordIntegral, ih]
    rfl

private theorem periodField_le : Curves.periodField ≤ curvePeriodField := by
  unfold Curves.periodField curvePeriodField
  apply IntermediateField.adjoin.mono
  rintro z ⟨A, hA, ha, hs, c, ⟨hc, ht⟩, h₀, h₁, l, rfl⟩
  refine ⟨A, hA, ha, hs.toSmooth, fun s => Sol.equivAlgHom (c s), hs.rankAtStalk,
    ?_, ht, h₀, h₁, l, (integral_eq c l 1).symm⟩
  exact continuousOn_pi.mp (Sol.isEmbedding.isInducing.continuousOn_iff.mp hc)

/-- The binary-shift criterion for every real element of the curve-period field. -/
theorem curvePeriod_binaryST {x : ℝ} (hx : (x:ℂ) ∈ curvePeriodField) : BinaryST x :=
  Shift.binary_of_integer (F := curvePeriodField.toSubfield) integer_subspace hx

theorem pi_binaryST : BinaryST Real.pi :=
  curvePeriod_binaryST (periodField_le (mem_periodReal.mp Approx.PiPeriod.assembled))

#print axioms pi_binaryST

end BinaryRank
