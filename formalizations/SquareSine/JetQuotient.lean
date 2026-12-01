import HomogeneousPullback

/-! Adapted from OpenAI's AffineJetPolynomial, CompactJetPolynomial and
AdmissibleJetPackets at 3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0).
The quotient is the power of the product of the individual center ideals. -/
namespace MO83550Jet
noncomputable section

open OAI OAI.PiExponent AlgebraicGeometry
open AdmissibleBlowupGeometry AdmissibleJetPackets AdmissibleMatrixInterpolation
open AffineJetCoefficientInterface MvPolynomial

theorem polynomialIdeal_explicit {m K : ℕ} (c : Fin K → Fin m → ℂ)
    (T : Fin m → ℕ) (E : Fin (m+1) → ℕ) :
    CompactLogJetIdeal.polynomialIdeal c T E =
      ∏ j : Fin K, Ideal.span (Set.range (fun i : Fin (m+1) =>
        (Fin.cases (X 0 - 1) (fun k : Fin m => X k.succ - C (c j k) -
          Polynomial.aeval (X 0 - 1) (PowerSeries.trunc (T k) (PowerSeries.log ℂ))) i) ^ E i)) := by
  have hcoord (j) : CompactJetPolynomial.coordinates (c j) (CompactJetPolynomial.logPolynomials T) =
      Fin.cases (X 0 - 1) (fun k : Fin m => X k.succ - C (c j k) -
        Polynomial.aeval (X 0 - 1) (PowerSeries.trunc (T k) (PowerSeries.log ℂ))) := by
    funext i
    cases i using Fin.cases with
    | zero => exact AlgebraicJetPackets.inverseTriangularMap_X_zero _ _
    | succ i => exact AlgebraicJetPackets.inverseTriangularMap_X_succ _ _ i
  simp only [CompactLogJetIdeal.polynomialIdeal, CompactJetPolynomial.powerIdeal, hcoord]

theorem homogeneous_quotient_of_jetRestriction {ν Λ D : ℝ} (d : AdmissibleParameters ν Λ D)
    (n : ℕ) (hjet : Function.Surjective
      (BlowupJetSurjectivity.jetRestriction (centerIdeal d) (hyperplane d) n))
    (e : Frame (affineChart d) (hyperplane d))
    (hrep : ∀ s : Sections (hyperplane d) n,
      ∃ c : ℂ, ∃ P : homogeneousSubmodule (Index d) ℂ n,
        sectionPolynomial d n e s =
          C c * aeval (fun i => monomial (exponents d i) (1 : ℂ)) P.val) :
    Function.Surjective (fun u : ℂ × homogeneousSubmodule (Index d) ℂ n =>
      Ideal.Quotient.mk (CompactLogJetIdeal.polynomialIdeal
        d.curveCenters (logCutoff d) (scale d).jetPowers ^ n)
          (C u.1 * aeval (fun i => monomial (exponents d i) (1 : ℂ)) u.2.val)) := by
  have hs : (((centerIdeal d)^n).support : Set (compactification d)) ⊆
      (affineChart d).opensRange := by
    cases n with
    | zero => simp
    | succ n => simpa using centerIdeal_support_subset_chart d
  have hq := AffineJetPolynomial.polynomialQuotient_surjective_of_jetRestriction
    (centerIdeal d) (hyperplane d) n (affineChart d) e
    (CompactLogJetIdeal.polynomialIdeal d.curveCenters (logCutoff d) (scale d).jetPowers)
    (centerIdeal_restrict d) hs hjet
  intro q
  obtain ⟨s, hs⟩ := hq q
  obtain ⟨c, P, hP⟩ := hrep s
  refine ⟨(c, P), ?_⟩
  change Ideal.Quotient.mk _ (sectionPolynomial d n e s) = q at hs
  simpa only [hP] using hs

theorem eventual_homogeneous_quotient {ν Λ D : ℝ} (d : AdmissibleParameters ν Λ D)
    (hjet : ∀ᶠ n : ℕ in Filter.atTop, Function.Surjective
      (BlowupJetSurjectivity.jetRestriction (centerIdeal d) (hyperplane d) n)) :
    ∀ᶠ n : ℕ in Filter.atTop, Function.Surjective
      (fun u : ℂ × homogeneousSubmodule (Index d) ℂ n =>
        Ideal.Quotient.mk (CompactLogJetIdeal.polynomialIdeal
          d.curveCenters (logCutoff d) (scale d).jetPowers ^ n)
            (C u.1 * aeval (fun i => monomial (exponents d i) (1 : ℂ)) u.2.val)) := by
  filter_upwards [hjet, MO83550PullbackGeometry.eventual_section_representation d] with n hj hr
  obtain ⟨e⟩ := actualFrame_exists d
  exact homogeneous_quotient_of_jetRestriction d n hj e (hr e)

end
end MO83550Jet

#print axioms MO83550Jet.polynomialIdeal_explicit
#print axioms MO83550Jet.homogeneous_quotient_of_jetRestriction
#print axioms MO83550Jet.eventual_homogeneous_quotient
