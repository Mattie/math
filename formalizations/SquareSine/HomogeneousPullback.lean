import OAI.NumberTheory.PiExponent.Approximation.WeightedGlobalSectionBound
import OAI.NumberTheory.PiExponent.Approximation.AdmissibleMatrixFrame
import OAI.NumberTheory.PiExponent.Jets.AdmissibleJetPackets

/- The coefficient identities below adapt OpenAI's GlobalPolynomialWeightedBound
and WeightedPullbackDegree (Apache 2.0, revision 3344da59991ed94f9ba711217b29c1d760badfa6).
They keep the homogeneous representative and the scalar relating the two frames. -/
namespace MO83550PullbackGeometry
noncomputable section
open OAI OAI.PiExponent AlgebraicGeometry CategoryTheory
open OAI.PiExponentSeshadri.Geometry OAI.PiExponentSeshadri.Frames OAI.PiExponentSeshadri.Projective
open WeightedCompactification WeightedSliceDegree AffineJetPolynomial AffineJetCoefficientFrame
open AffineJetCoefficientInterface

private theorem coefficient_factor {X Y : Scheme.{0}} {K ι B : Type}
    [Field K] [CommRing B] (L : LineBundle Y) (f : X ⟶ Y)
    (φ : Spec (CommRingCat.of (MvPolynomial ι K)) ⟶ X) [IsOpenImmersion φ]
    (V : Y.Opens) (g : Spec (CommRingCat.of (MvPolynomial ι K)) ⟶ V.toScheme)
    (hg : φ ≫ f = g ≫ V.ι) (n : ℕ)
    (e : (modulePow Y L.sheaf n).restrict V.ι ≅ structureSheaf V.toScheme)
    (E : Γ(Y,V) ≃+* B) (P : (structureSheaf Y ⟶ modulePow Y L.sheaf n) → B)
    (hP : GlobalPolynomialCoefficientLaw.CoefficientLaw V e E P)
    (ev : B →+* MvPolynomial ι K)
    (hev : ∀ q, (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial ι K))).hom
      (g.appTop (V.topIso.inv (E.symm q))) = ev q)
    (eTarget : Frame φ (L.pullback f)) (s : Sections L n) :
    ∃ c : K, AffineJetCoefficientInterface.coefficient φ (L.pullback f) n eTarget
      (pullbackPowerSection L f n s) = MvPolynomial.C c * ev (P s) := by
  obtain ⟨F, hF⟩ := GlobalPolynomialCoefficientLaw.exists_power_frame_of_law
    L f φ V g hg n e E P hP ev hev
  erw [AffineJetCoefficientInterface.coefficient_eq,
    AffineJetCoefficientFrame.polynomialCoefficient_eq]
  let G := AffineJetCoefficientFrame.polynomialPowerFrame φ (L.pullback f) n eTarget
  let E₀ := (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial ι K))).hom
  obtain ⟨c, _, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp
    ((frameChange F G).isUnit.map E₀.hom)
  refine ⟨c, ?_⟩
  rw [coefficient_change F G, map_mul, hF s]
  exact congrArg (· * ev (P s)) hc

variable {K ι σ : Type} [Field K]
section
attribute [local irreducible] Frame Sections AffineJetCoefficientInterface.coefficient
  WeightedCompactification.affineChartMap
  AdmissibleBlowupGeometry.affineChart AdmissibleBlowupGeometry.hyperplane
  ProjectiveO1.lineBundle ProjectiveO1.coordinateSection ProjectiveO1.scalars
  ProjectiveO1.coordinateCocycle PiExponentSeshadri.Projective.sectionsMorphism
  PiExponentSeshadri.Projective.CoordinateAtlas.morphism PiExponentSeshadri.Projective.atlasOfFramedSections
  ProjectiveO1.globalSectionChartPolynomial
  ProjectiveIntrinsicCoefficientLaw.CoordinateData.polynomial
  ProjectiveIntrinsicCoefficientLaw.CoordinateData.frame
  ProjectiveIntrinsicCoefficientLaw.CoordinateData.ringEquiv

theorem pullback_polynomial (a : σ → ι →₀ ℕ) (z : σ) (hz : a z = 0)
    (coordinate : ι → σ) (hcoordinate : ∀ i, a (coordinate i) = Finsupp.single i 1)
    (n : ℕ)
    (e : Frame (affineChartMap (R := K) a z hz coordinate hcoordinate)
      (lineBundle (R := K) a))
    (s : Sections (ProjectiveO1.lineBundle (R := K) (σ := σ)) n)
    (p : MvPolynomial.homogeneousSubmodule σ K n)
    (hp : dehomogenize z p.val = ProjectiveO1.globalSectionChartPolynomial (R := K) (σ := σ) n z
      (ProjectiveSectionInterface.sectionHom (ProjectiveO1.lineBundle (R := K) (σ := σ)) n s)) :
    ∃ c : K, AffineJetCoefficientInterface.coefficient (affineChartMap (R := K) a z hz coordinate hcoordinate)
        (lineBundle (R := K) a) n e
        (ProjectiveSectionInterface.pullback (ProjectiveO1.lineBundle (R := K) (σ := σ))
          (projectiveMonomialMap (R := K) a) n s) =
      MvPolynomial.C c * MvPolynomial.aeval (fun j => MvPolynomial.monomial (a j) (1 : K)) p.val := by
  let D := ProjectiveIntrinsicCoefficientLaw.intrinsicData (R := K) (σ := σ)
  let ev : MvPolynomial (ChartVariables z) K →+* MvPolynomial ι K :=
    (MvPolynomial.aeval (R := K) (fun j : ChartVariables z =>
      MvPolynomial.monomial (a j.val) (1 : K))).toRingHom
  obtain ⟨c, hc⟩ := coefficient_factor
    (X := Proj (imageGrade (R := K) a)) (Y := D.scheme) (K := K) (ι := ι)
    (B := MvPolynomial (ChartVariables z) K)
    (ProjectiveIntrinsicCoefficientLaw.intrinsicBundle (R := K) (σ := σ))
    (projectiveMonomialMap (R := K) a)
    (affineChartMap (R := K) a z hz coordinate hcoordinate)
    (D.chartOpen z) (WeightedChartRingEvaluation.chartFactor (R := K) a z hz coordinate hcoordinate)
    (WeightedChartRingEvaluation.chartFactor_comp (R := K) a z hz coordinate hcoordinate) n
    (D.frame n z) (D.ringEquiv z) (D.polynomial n z)
    (ProjectiveIntrinsicCoefficientLaw.intrinsic_law (R := K) n z) ev
    (by
      intro q
      dsimp only [D]
      rw [ProjectiveIntrinsicCoefficientLaw.intrinsic_ringEquiv]
      exact WeightedChartRingEvaluation.chartFactor_pullback (R := K) a z hz coordinate hcoordinate q)
    e s
  refine ⟨c, hc.trans ?_⟩
  congr 1
  change ev (D.polynomial n z (ProjectiveSectionInterface.sectionHom _ n s)) = _
  dsimp only [D]
  rw [ProjectiveIntrinsicCoefficientLaw.intrinsic_polynomial]
  exact (congrArg ev hp.symm).trans
    (WeightedHomogeneousSubstitution.dehomogenize_substitution a z hz p.val)

end

open AdmissibleBlowupGeometry AdmissibleJetPackets

theorem eventual_section_representation {ν Λ D : ℝ} (d : AdmissibleParameters ν Λ D) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ e : Frame (affineChart d) (hyperplane d),
      ∀ s : Sections (hyperplane d) n,
      ∃ c : ℂ, ∃ p : MvPolynomial.homogeneousSubmodule (Index d) ℂ n,
        sectionPolynomial d n e s = MvPolynomial.C c * MvPolynomial.aeval
          (fun j => MvPolynomial.monomial (exponents d j) (1 : ℂ)) p.val := by
  obtain ⟨N, hN⟩ := ProjectiveSectionInterface.eventual_homogeneous_extension
    (WeightedCompactification.projectiveMonomialMap (R := ℂ) (exponents d))
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  intro e s
  obtain ⟨t,p,ht,hp⟩ := hN n hn s
  obtain ⟨c,hc⟩ := pullback_polynomial (exponents d) (constantIndex d)
    ((scale d).exponents_constant d.curveDegreeWeights_pos) (coordinateIndex d)
    ((scale d).exponents_coordinate d.curveDegreeWeights_pos) n e t p (hp (constantIndex d))
  exact ⟨c, p, ht ▸ hc⟩

end
end MO83550PullbackGeometry

#print axioms MO83550PullbackGeometry.eventual_section_representation

