import BlowupAmpleness
import JetsInterpolation
import OAI.NumberTheory.PiExponent.Approximation.WeightedGlobalSectionBound
import OAI.NumberTheory.PiExponent.Approximation.AdmissibleMatrixFrame
import OAI.NumberTheory.PiExponent.Jets.AffineJetFramedPackets

namespace PiClose

noncomputable section
open scoped BigOperators
open OAI OAI.PiExponent AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry
open BlowupGeometry WeightedGeometryScale

private theorem blowup_weightedPole_div {ι : Type} [Fintype ι]
    (w z : ι → ℚ) {b : ℚ} (hb : 0 < b) :
    WeightedCurveDegree.weightedPole (fun i => w i / b) z =
      b * WeightedCurveDegree.weightedPole w z := by
  unfold WeightedCurveDegree.weightedPole
  have he : (fun i : Option ι => i.elim 0 (fun j => -z j / (w j / b))) =
      fun i : Option ι => b * i.elim 0 (fun j => -z j / w j) := by
    funext i
    cases i <;> simp [div_div_eq_mul_div, mul_comm]
    ring
  rw [he]
  apply le_antisymm
  · apply Finset.sup'_le
    intro i hi
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun i : Option ι => i.elim 0 (fun j => -z j / w j)) hi) hb.le
  · obtain ⟨i,hi,heq⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Option ι)))
      Finset.univ_nonempty (fun i => i.elim 0 (fun j => -z j / w j))
    rw [heq]
    exact Finset.le_sup' (fun i : Option ι => b * i.elim 0 (fun j => -z j / w j)) hi

theorem blowup_weightedDegree_div {E ι : Type} [Field E] [Algebra ℂ E] [Fintype ι]
    (hfinite : ∀ f : E, Transcendental ℂ f → FiniteDimensional (IntermediateField.adjoin ℂ {f}) E)
    (z : ι → E) (w : ι → ℚ) {b : ℚ} (hb : 0 < b) :
    CurveContactSum.weightedDegree hfinite z (fun i => w i / b) =
      (b : ℝ) * CurveContactSum.weightedDegree hfinite z w := by
  classical
  have he : CurveContactSum.weightedPoleDivisor hfinite z (fun i => w i / b) =
      b • CurveContactSum.weightedPoleDivisor hfinite z w := by
    ext p
    rw [CurveContactSum.weightedPoleDivisor_apply, Finsupp.smul_apply,
      CurveContactSum.weightedPoleDivisor_apply]
    exact blowup_weightedPole_div w _ hb
  simp only [CurveContactSum.weightedDegree, he, Finsupp.sum, Finsupp.support_smul_eq hb.ne']
  simp only [Finsupp.smul_apply, smul_eq_mul, Rat.cast_mul, Finset.mul_sum]

theorem BlowupCurveGap.div_weights {m K : ℕ} {w v : Fin (m+1) → ℚ}
    {c : Fin K → Fin m → ℂ} {β : ℝ} (hgap : BlowupCurveGap w v c β)
    {b : ℚ} (hb : 0 < b) :
    BlowupCurveGap (fun i => w i / b) v c ((b : ℝ) * β) := by
  intro E _ _ _ z hgen ht
  rw [blowup_weightedDegree_div _ _ _ hb, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hgap E z hgen ht) (by exact_mod_cast hb.le)

theorem blowup_supportBound (d : Data) :
    ProjectiveCoefficientBound.EventualBound (affineChart d) (hyperplane d)
      (fun i => (d.curveDegreeWeights i : ℝ)) (scale d).radius := by
  unfold affineChart hyperplane
  apply WeightedGlobalSectionBound.eventual_supportBound
  intro j
  have h := (scale d).budget d.curveDegreeWeights_pos j
  rw [Finsupp.weight_eq_sum]
  simp only [nsmul_eq_mul, mul_comm]
  exact_mod_cast h

theorem blowup_packets (d : Data) {β : ℝ} (hβ : 1 < β)
    (hgap : BlowupCurveGap d.curveDegreeWeights d.curveJetWeights d.curveCenters β) :
    ∃ N : ℕ, ∀ n, N ≤ n →
      ∀ q : JetRows d.K d.curveJetWeights (n * (scale d).radius) → ℂ,
        ∃ P : MvPolynomial (Fin (d.m+1)) ℂ,
          (∀ e ∈ P.support, jetWeight d.curveDegreeWeights e ≤ n * (scale d).radius) ∧
          ∀ r : JetRows d.K d.curveJetWeights (n * (scale d).radius),
            MvPowerSeries.coeff r.2.1 (FormalLogJet.formalJet (d.curveCenters r.1) P) = q r := by
  obtain ⟨N,hN⟩ := eventual_jetRestriction d hβ hgap
  obtain ⟨M,hM⟩ := blowup_supportBound d
  obtain ⟨frame⟩ := AdmissibleMatrixInterpolation.monomialFrame_exists (R := ℂ)
    (exponents d) (constantIndex d) ((scale d).exponents_constant d.curveDegreeWeights_pos)
    (coordinateIndex d) ((scale d).exponents_coordinate d.curveDegreeWeights_pos)
  refine ⟨max N M, fun n hn q => ?_⟩
  have he (i : Fin (d.m+1)) : (scale d).radius ≤ ((scale d).jetPowers i : ℚ) *
      d.curveJetWeights i := by
    rw [mul_comm, (scale d).jetPowers_eq]
  have hs : (((centerIdeal d)^n).support : Set (compactification d)) ⊆
      (affineChart d).opensRange := by
    cases n with
    | zero => simp
    | succ n => simpa using centerIdeal_support_subset_chart d
  have hp := AffineJetFramedPackets.surjective_of_jetRestriction d.curveCenters
    d.centers_injective (logCutoff d) (scale d).jetPowers (scale d).jetPowers_pos
    d.curveJetWeights d.curveJetWeights_pos (fun i => (logCutoff_strict d i).le)
    (scale d).radius he n (affineChart d) (centerIdeal d) (hyperplane d) frame
    (centerIdeal_restrict d) hs (hN n ((le_max_left N M).trans hn))
  have hw (e : Fin (d.m+1) →₀ ℕ) :
      Finsupp.weight d.curveJetWeights e = jetWeight d.curveJetWeights e := by
    simp only [jetWeight, Finsupp.weight_eq_sum, nsmul_eq_mul, mul_comm]
  obtain ⟨s,hs'⟩ := hp (fun j e => q ⟨j,⟨e.1, by simpa only [← hw] using e.2⟩⟩)
  let P := AffineJetCoefficientInterface.coefficient (affineChart d) (hyperplane d) n frame s
  refine ⟨P, ?_, ?_⟩
  · intro e he'
    have hb := hM n ((le_max_right N M).trans hn) frame s e he'
    have h := FormalMatrixBridge.cast_finsupp_weight d.curveDegreeWeights e
    have hc : (jetWeight d.curveDegreeWeights e : ℝ) ≤
        (n : ℝ) * (scale d).radius := by
      convert hb using 1
      simp only [jetWeight, Finsupp.weight_eq_sum, nsmul_eq_mul, Rat.cast_sum,
        Rat.cast_mul, Rat.cast_natCast, mul_comm]
    exact_mod_cast hc
  · intro r
    have h := congrFun (congrFun hs' r.1) ⟨r.2.1, by simpa only [hw] using r.2.2⟩
    exact h

theorem blowup_full_interpolation_of_gap {m K : ℕ} {w v : Fin (m+1) → ℚ}
    (a : Fin m → ℂ) (ha : Function.Injective (jetCentres (K := K) a))
    (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    {b : ℚ} {β : ℝ} (hb : 0 < b) (hβ : 1 < (b : ℝ) * β)
    (hgap : BlowupCurveGap w v (jetCentres (K := K) a) β) :
    WeightedJetInterpolation w v b (fullJetCoeff (K := K) a) := by
  let d : Data := ⟨m, K, fun i => w i / b, v, fun i => div_pos (hw i) hb, hv,
    jetCentres a, ha⟩
  obtain ⟨N,hN⟩ := blowup_packets d hβ (hgap.div_weights hb)
  let R : ℚ := (scale d).radius
  have hR : 0 < R := by unfold R; exact_mod_cast (scale d).radius_pos
  refine ⟨b * ((N : ℚ) + 1) * R, ?_⟩
  intro H hH q
  let k : ℕ := ⌈H / R⌉₊
  let n : ℕ := N + k
  have hk0 : H / R ≤ (k : ℚ) := Nat.le_ceil _
  have hk1 : (k : ℚ) < H / R + 1 := Nat.ceil_lt_add_one (div_nonneg hH hR.le)
  have hn0 : H ≤ (n : ℚ) * R := by
    have h := (div_le_iff₀ hR).1 hk0
    dsimp [n]
    push_cast
    nlinarith
  have hn1 : (n : ℚ) * R ≤ H + ((N : ℚ) + 1) * R := by
    have h := (lt_div_iff₀ hR).1 (show (k : ℚ) - 1 < H / R by linarith)
    dsimp [n]
    push_cast
    linarith
  classical
  let q' : JetRows K v ((n : ℚ) * R) → ℂ :=
    fun r => if hr : jetWeight v r.2.1 < H then q ⟨r.1, ⟨r.2.1,hr⟩⟩ else 0
  obtain ⟨P,hP,hQ⟩ := hN n (Nat.le_add_right ..) q'
  refine ⟨P, ?_, ?_⟩
  · intro e he
    have h := hP e he
    change jetWeight (fun i => w i / b) e ≤ (n : ℚ) * R at h
    have heq : jetWeight (fun i => w i / b) e = jetWeight w e / b := by
      simp only [jetWeight, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [heq] at h
    have hl := (div_le_iff₀ hb).1 (h.trans hn1)
    linarith only [hl]
  · intro r
    have h := hQ ⟨r.1,⟨r.2.1, r.2.2.trans_le hn0⟩⟩
    simpa only [q', dite_eq_left r.2.2, fullJetCoeff, d] using h

#print axioms blowup_full_interpolation_of_gap

end
end PiClose
