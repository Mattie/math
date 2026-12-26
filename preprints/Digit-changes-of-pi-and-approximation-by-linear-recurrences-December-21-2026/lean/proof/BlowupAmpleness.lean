import BlowupCurveModel
import OAI.NumberTheory.PiExponent.Ampleness.ExceptionalCurveDegree
import OAI.NumberTheory.PiExponent.Ampleness.NumericalAmplenessTheorem
import OAI.NumberTheory.PiExponent.Ampleness.BlowupJetSurjectivityComplete

namespace PiClose

noncomputable section
open scoped BigOperators
open OAI OAI.PiExponent AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry NumericalAmpleness
open BlowupGeometry CurveNormalizationModel

def blowupContactSum {m K : ℕ} {E : Type} [Field E] [Algebra ℂ E]
    [Algebra.EssFiniteType ℂ E] (z : Fin (m+1) → E) (c : Fin K → Fin m → ℂ)
    (v : Fin (m+1) → ℚ) (htrdeg : Algebra.trdeg ℂ E = 1)
    (hz : ∃ i, Transcendental ℂ (z i)) : ℝ :=
  let hf := CurveParameterFinite.finite_over_every_parameter ℂ E htrdeg
  let hr := PlaceLocalRing.residue_integral htrdeg.le
  ∑ p ∈ CurveContactFamily.places hf z c hz,
    (CurveContactFamily.contact hr hf z c hz v p : ℝ)

def BlowupCurveGap {m K : ℕ} (w v : Fin (m+1) → ℚ) (c : Fin K → Fin m → ℂ)
    (β : ℝ) : Prop :=
  ∀ (E : Type) [Field E] [Algebra ℂ E] [Algebra.EssFiniteType ℂ E]
    (z : Fin (m+1) → E) (hgen : IntermediateField.adjoin ℂ (Set.range z) = ⊤)
    (htrdeg : Algebra.trdeg ℂ E = 1),
    β * blowupContactSum z c v htrdeg (CurveInequality.nonconstant_coordinates z hgen htrdeg) ≤
      CurveContactSum.weightedDegree (CurveParameterFinite.finite_over_every_parameter ℂ E htrdeg) z w

namespace BlowupGeometry

theorem exists_ampleExponent (d : Data) : ∃ a : ℕ, 1 < a ∧ (((A d).pow a).tensor (J d)).IsAmple :=
  PiExponentSeshadri.BlowupGluing.exists_ample_exceptional_power_gt_one
    (centerIdeal d) (centerIdeal_support_ne_top d) (hyperplane d) (hyperplane_ample d)

def ampleExponent (d : Data) : ℕ := (exists_ampleExponent d).choose

theorem ampleExponent_gt_one (d : Data) : 1 < ampleExponent d :=
  (exists_ampleExponent d).choose_spec.1

def H (d : Data) : LineBundle (blowup d) := ((A d).pow (ampleExponent d)).tensor (J d)

theorem H_ample (d : Data) : (H d).IsAmple :=
  (exists_ampleExponent d).choose_spec.2

theorem actual_curve_degrees (d : Data) (C : IntegralCurve (blowup d))
    (r : BlowupCurveModel.ModelData d C) :
    letI := r.field
    letI := r.algebra
    letI := r.essFiniteType
    (curveDegree (structureMap d) (A d) C : ℝ) =
      ((scale d).radius : ℝ) * CurveContactSum.weightedDegree
        (CurveParameterFinite.finite_over_every_parameter ℂ r.E r.trdeg_one)
        r.coordinates d.curveDegreeWeights ∧
    (curveDegree (structureMap d) (J d) C : ℝ) =
      -((scale d).radius : ℝ) * blowupContactSum r.coordinates d.curveCenters d.curveJetWeights
        r.trdeg_one (CurveInequality.nonconstant_coordinates r.coordinates
          r.coordinates_generate r.trdeg_one) := by
  let := r.field
  let := r.algebra
  let := r.essFiniteType
  let := r.parameterFinite
  let := r.normalizationFinite
  let := r.chartIso
  let hf := CurveParameterFinite.finite_over_every_parameter ℂ r.E r.trdeg_one
  have hA := CurveNormalizedDegreeTransfer.weighted_curveDegree
    (exponents d) r.coordinates (constantIndex d)
    ((scale d).exponents_constant d.curveDegreeWeights_pos)
    (coordinateIndex d) ((scale d).exponents_coordinate d.curveDegreeWeights_pos)
    (structureMap d) (H d) (H_ample d) C r.parameter r.parameter_transcendental
    r.normalization r.normalization_over r.chart r.chart_nonempty
    (projection d) r.generic_coordinates d.curveDegreeWeights d.curveDegreeWeights_pos
    (by exact_mod_cast (scale d).radius_pos) (scale d).degreePowers
    (scale d).degreePowers_eq (pureIndex d)
    ((scale d).exponents_pure d.curveDegreeWeights_pos)
    ((scale d).budget d.curveDegreeWeights_pos) hf
  have hgeneric : parameterCurveGenericPoint r.parameter r.parameter_transcendental ≫
      (r.normalization ≫ C.embedding) ≫ projection d =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval r.coordinates).toRingHom) ≫
        affineChart d := by
    have heval : (MvPolynomial.aeval r.coordinates).toRingHom =
        MvPolynomial.eval₂Hom (algebraMap ℂ r.E) r.coordinates := by
      apply RingHom.ext
      intro P
      exact MvPolynomial.aeval_def r.coordinates P
    rw [heval]
    simpa only [Category.assoc, CurveMonomialMap.genericMonomialMap, affineChart] using
      r.generic_coordinates
  have hd := CurveNormalizedDegreeTransfer.curveDegree_eq_normalized
    (structureMap d) (H d) (H_ample d) C r.parameter r.parameter_transcendental
    r.normalization r.normalization_over r.chart r.chart_nonempty (J d)
  have hn := ExceptionalCurveDegree.compactIdeal_degree_eq_neg_contact_sum
    r.parameter r.parameter_transcendental d.curveCenters d.centers_injective
    (logCutoff d) (scale d).jetPowers (scale d).jetPowers_pos
    d.curveJetWeights d.curveJetWeights_pos (scale d).radius (scale d).jetPowers_eq
    (logCutoff_strict d) (affineChart d) (compactificationStructureMap d) (affineChart_over d)
    (projection d) (J d) (exceptionalInclusion d) (exceptional_presents d)
    (r.normalization ≫ C.embedding) r.coordinates
    (CurveInequality.nonconstant_coordinates r.coordinates r.coordinates_generate r.trdeg_one)
    hgeneric (PlaceLocalRing.residue_integral r.trdeg_one.le) hf
  refine ⟨hA, (congrArg (fun n : ℤ => (n : ℝ)) hd).trans ?_⟩
  have hh := congrArg (fun a : ℚ => (a : ℝ)) hn
  simpa only [blowupContactSum, Rat.cast_intCast, Rat.cast_mul, Rat.cast_neg,
    Rat.cast_natCast, Rat.cast_sum, hf] using hh

theorem interpolationBundle_ample (d : Data) {β : ℝ} (hβ : 1 < β)
    (hgap : BlowupCurveGap d.curveDegreeWeights d.curveJetWeights d.curveCenters β) :
    ((A d).tensor (J d)).IsAmple := by
  let σ := β - 1
  have hσ : 0 < σ := sub_pos.mpr hβ
  let a := ampleExponent d
  have ha := ampleExponent_gt_one d
  have hample := H_ample d
  apply NumericalAmpleness.isAmple_of_uniform_curve_margin (structureMap d) (H d)
    ((A d).tensor (J d)) hample (BlowupCurveMargin.marginCoefficient a σ)
    (BlowupCurveMargin.marginCoefficient_pos ha hσ)
  intro C
  by_cases hc : ∃ x : compactification d, Set.range (C.embedding ≫ projection d) ⊆ {x}
  · obtain ⟨x,hx⟩ := hc
    exact BlowupCurveMargin.margin_of_contracted (structureMap d) (projection d)
      (hyperplane d) (J d) a ha hample σ hσ C x hx
  · by_cases hm : ∃ y : C.scheme, (C.embedding ≫ projection d) y ∈ (affineChart d).opensRange
    · obtain ⟨r⟩ := BlowupCurveModel.existsModelData d C hc hm
      let := r.field
      let := r.algebra
      let := r.essFiniteType
      obtain ⟨hA,hJ⟩ := actual_curve_degrees d C r
      have hg := hgap r.E r.coordinates r.coordinates_generate r.trdeg_one
      have hr : 0 ≤ ((scale d).radius : ℝ) := by positivity
      have hg' := mul_le_mul_of_nonneg_left hg hr
      apply BlowupCurveMargin.margin_of_nonnegative_degree (structureMap d) (A d) (J d)
        a ha hample σ hσ C
      rw [hA, hJ]
      dsimp [σ]
      nlinarith only [hg']
    · exact BlowupCurveMargin.margin_of_image_outside_chart (structureMap d) (centerIdeal d)
        (projection d) (A d) (J d) (exceptionalInclusion d) (exceptional_presents d)
        a ha hample σ hσ C (affineChart d).opensRange (centerIdeal_support_subset_chart d)
        (fun y hy => hm ⟨y,hy⟩)

theorem eventual_jetRestriction (d : Data) {β : ℝ} (hβ : 1 < β)
    (hgap : BlowupCurveGap d.curveDegreeWeights d.curveJetWeights d.curveCenters β) :
    ∃ N, ∀ n, N ≤ n → Function.Surjective
      (BlowupJetSurjectivity.jetRestriction (centerIdeal d) (hyperplane d) n) := by
  apply BlowupJetSurjectivity.eventual_blowup_jetRestriction_surjective
    (compactificationStructureMap d)
  apply PiExponent.AmpleIso.isAmple_of_sheaf_iso ((A d).tensor (J d))
    (BlowupJetSurjectivity.blowupBundle (centerIdeal d) (hyperplane d))
    (moduleTensorComm (A d).sheaf (J d).sheaf)
  exact interpolationBundle_ample d hβ hgap

end BlowupGeometry
end
end PiClose
