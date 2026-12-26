import BlowupFull

namespace PiClose

noncomputable section
open scoped BigOperators
open OAI OAI.PiExponent

/-- The curve inequality restricted to the fibre Y=1. The longitudinal
jet weight is fixed to one and the pole degree is the additive pole degree. -/
def BlowupFibreCurveGap {m K : ℕ} (w v : Fin m → ℚ) (c : Fin K → Fin m → ℂ)
    (β : ℝ) : Prop :=
  ∀ (E : Type) [Field E] [Algebra ℂ E] [Algebra.EssFiniteType ℂ E]
    (x : Fin m → E)
    (hgen : IntermediateField.adjoin ℂ (Set.range (CurveContactFamily.fibre x)) = ⊤)
    (ht : Algebra.trdeg ℂ E = 1),
    β * blowupContactSum (CurveContactFamily.fibre x) c (Fin.cons 1 v) ht
        (CurveInequality.nonconstant_coordinates (CurveContactFamily.fibre x) hgen ht) ≤
      CurveContactSum.weightedDegree (CurveParameterFinite.finite_over_every_parameter ℂ E ht) x w

private theorem blowup_YminusOne_degree {m : ℕ} (w : Fin (m+1) → ℚ)
    (hw : ∀ i, 0 < w i) :
    ∀ e ∈ (MvPolynomial.X (0 : Fin (m+1)) - 1 : MvPolynomial (Fin (m+1)) ℂ).support,
      Finsupp.weight (fun i => (w i : ℝ)) e ≤ (w 0 : ℝ) := by
  classical
  intro e he
  have hh := MvPolynomial.support_sub (Fin (m+1)) (MvPolynomial.X 0 : MvPolynomial (Fin (m+1)) ℂ) 1 he
  simp only [Finset.mem_union, MvPolynomial.support_X, Finset.mem_singleton,
    MvPolynomial.support_one] at hh
  rcases hh with rfl | rfl
  · simp [Finsupp.weight_single]
  · simpa using (hw 0).le

private theorem blowup_formalJet_YminusOne {m : ℕ} (c : Fin m → ℂ)
    (v : Fin (m+1) → ℚ) (hv : ∀ i, 0 < v i) :
    FormalLogJet.formalJet c (MvPolynomial.X 0 - 1) ∈
      JetGeometry.rationalWeightedIdeal v (fun i => (hv i).le) (v 0) := by
  have h : FormalLogJet.formalJet c (MvPolynomial.X 0 - 1) = MvPowerSeries.X 0 := by
    simp
  rw [h]
  exact FormalLogTruncation.X_mem_rationalWeightedIdeal v (fun i => (hv i).le) 0

theorem BlowupFibreCurveGap.extend {m K : ℕ} {w v : Fin m → ℚ}
    {c : Fin K → Fin m → ℂ} {β : ℝ} (hgap : BlowupFibreCurveGap w v c β)
    (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    {w₀ : ℚ} (hw₀ : 0 < w₀) (hβ : 0 ≤ β) (hβw : β * (w₀ : ℝ) ≤ 1) :
    BlowupCurveGap (Fin.cons w₀ w) (Fin.cons 1 v) c β := by
  intro E _ _ _ z hg ht
  let f := CurveParameterFinite.finite_over_every_parameter ℂ E ht
  by_cases hY : z 0 = 1
  · let x : Fin m → E := fun i => z i.succ
    have hz : z = CurveContactFamily.fibre x := by
      funext i
      cases i using Fin.cases with
      | zero => exact hY
      | succ i => rfl
    revert hg
    rw [hz]
    intro hg
    have he := FibreContact.weightedDegree_one f (Fin.cons w₀ w) x
    exact (hgap E x hg ht).trans_eq he.symm
  · let q := (MvPolynomial.X (0 : Fin (m+1)) - 1 : MvPolynomial (Fin (m+1)) ℂ)
    let V : Fin (m+1) → ℚ := Fin.cons 1 v
    let W : Fin (m+1) → ℚ := Fin.cons w₀ w
    have hV (i : Fin (m+1)) : 0 < V i := by
      cases i using Fin.cases <;> simp [V, hv]
    have hW (i : Fin (m+1)) : 0 < W i := by
      cases i using Fin.cases <;> simp [W, hw, hw₀]
    let hr := PlaceLocalRing.residue_integral ht.le
    let hz := CurveInequality.nonconstant_coordinates z hg ht
    have hq : MvPolynomial.aeval z q ≠ 0 := by
      simp [q, sub_ne_zero.mpr hY]
    have hsum := CurveContactSum.polynomial_contact_sum_le f z W hW w₀ 1
      (by exact_mod_cast hw₀.le) q (blowup_YminusOne_degree W hW) hq
      (CurveContactFamily.places f z c hz)
      (fun p => (CurveContactFamily.contact hr f z c hz V p : ℝ)) ?_
    · rw [one_mul] at hsum
      have hh := mul_le_mul_of_nonneg_left hsum hβ
      have hm := mul_le_mul_of_nonneg_right hβw
        (CurveContactSum.weightedDegree_nonneg f z W)
      unfold blowupContactSum
      dsimp only
      nlinarith only [hh, hm]
    · intro p hp
      have hh := CurveContactFamily.logWord_order_lower hr f z c hz V hV (V 0) q
        (fun j => blowup_formalJet_YminusOne (c j) V hV) []
        (by simpa [PiExponentApprox.polynomialFrameWord] using hq) p hp
      have hV0 : V 0 = 1 := rfl
      norm_num [hV0, PiExponentApprox.polynomialFrameWord] at hh
      simpa using (show (CurveContactFamily.contact hr f z c hz V p : ℝ) ≤
        (WeightedPolynomialPole.coordinateOrder p.valuation (MvPolynomial.aeval z q) : ℝ) by
        exact_mod_cast hh)

def blowupFibrePolynomial (m : ℕ) :
    MvPolynomial (Fin (m+1)) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
  MvPolynomial.aeval (Fin.cons 1 MvPolynomial.X)

theorem blowupFibrePolynomial_monomial {m : ℕ} (d : Fin (m+1) →₀ ℕ) (a : ℂ) :
    blowupFibrePolynomial m (MvPolynomial.monomial d a) = MvPolynomial.monomial d.tail a := by
  classical
  rw [blowupFibrePolynomial, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, one_pow, one_mul, MvPolynomial.algebraMap_eq]
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [Finsupp.tail_apply]

theorem blowupFibrePolynomial_support {m : ℕ} (P : MvPolynomial (Fin (m+1)) ℂ)
    (d : Fin m →₀ ℕ) (hd : d ∈ (blowupFibrePolynomial m P).support) :
    ∃ e ∈ P.support, e.tail = d := by
  classical
  by_contra! h
  apply (MvPolynomial.mem_support_iff.mp hd)
  rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro e he
  rw [blowupFibrePolynomial_monomial]
  simp [MvPolynomial.coeff_monomial, h e he]

def blowupFibreSeries (m : ℕ) : MvPowerSeries (Fin (m+1)) ℂ →+*
    MvPowerSeries (Fin m) ℂ :=
  (PowerSeries.constantCoeff (R := MvPowerSeries (Fin m) ℂ)).comp
    (MvPowerSeries.finSuccEquiv ℂ m).toRingHom

theorem blowupFibreSeries_jet {m : ℕ} (c : Fin m → ℂ)
    (P : MvPolynomial (Fin (m+1)) ℂ) :
    blowupFibreSeries m (FormalLogJet.formalJet c P) =
      OrdinaryAuxiliaryJet.formalJet c (blowupFibrePolynomial m P) := by
  have hh : (blowupFibreSeries m).comp (FormalLogJet.formalJet c).toRingHom =
      (OrdinaryAuxiliaryJet.formalJet c).toRingHom.comp (blowupFibrePolynomial m).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [blowupFibreSeries, PowerSeries.algebraMap_apply]
    · intro i
      cases i using Fin.cases with
      | zero =>
        simp [blowupFibreSeries, blowupFibrePolynomial, MvPowerSeries.finSuccEquiv_X_zero]
      | succ i =>
        simp [blowupFibreSeries, blowupFibrePolynomial, OrdinaryAuxiliaryJet.formalJet,
          FormalLogJet.formalLog, FormalLogJet.liftSeries, MvPowerSeries.finSuccEquiv_C,
          MvPowerSeries.finSuccEquiv_X_succ]
  exact DFunLike.congr_fun hh P

theorem blowupFibrePolynomial_coeff {m K : ℕ} (a : Fin m → ℂ) (j : Fin K)
    (P : MvPolynomial (Fin (m+1)) ℂ) (d : Fin m →₀ ℕ) :
    ordinaryJetCoeff a j d (blowupFibrePolynomial m P) =
      fullJetCoeff a j (Finsupp.cons 0 d) P := by
  unfold ordinaryJetCoeff fullJetCoeff
  rw [← blowupFibreSeries_jet, blowupFibreSeries, RingHom.comp_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff]
  exact MvPowerSeries.coeff_coeff_finSuccEquiv _

theorem blowup_ordinary_interpolation_of_gap {m K : ℕ} {w v : Fin m → ℚ}
    (a : Fin m → ℂ) (ha : Function.Injective (jetCentres (K := K) a))
    (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    {b : ℚ} {β : ℝ} (hb : 0 < b) (hβ : 1 < (b : ℝ) * β)
    (hgap : BlowupFibreCurveGap w v (jetCentres (K := K) a) β) :
    WeightedJetInterpolation w v b (ordinaryJetCoeff (K := K) a) := by
  have hβ0 : 0 < β := by
    have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
    by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos hb'.le hn]
  obtain ⟨s,hs,hs'⟩ := exists_rat_btwn (inv_pos.mpr hβ0)
  have hs0 : 0 < s := by exact_mod_cast hs
  have hsβ : β * (s : ℝ) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right hs'.le hβ0.le
    rwa [inv_mul_cancel₀ hβ0.ne', mul_comm] at hh
  let W : Fin (m+1) → ℚ := Fin.cons s w
  let V : Fin (m+1) → ℚ := Fin.cons 1 v
  have hW (i : Fin (m+1)) : 0 < W i := by cases i using Fin.cases <;> simp [W, hw, hs0]
  have hV (i : Fin (m+1)) : 0 < V i := by cases i using Fin.cases <;> simp [V, hv]
  obtain ⟨B,hB⟩ := blowup_full_interpolation_of_gap a ha hW hV hb hβ
    (hgap.extend hw hv hs0 hβ0.le hsβ)
  refine ⟨B, ?_⟩
  intro H hH q
  classical
  have htail (d : Fin (m+1) →₀ ℕ) : jetWeight w d.tail ≤ jetWeight W d := by
    unfold jetWeight
    rw [Fin.sum_univ_succ]
    simp only [W, Fin.cons_zero, Fin.cons_succ, Finsupp.tail_apply]
    exact le_add_of_nonneg_left (mul_nonneg hs0.le (Nat.cast_nonneg _))
  let q' : JetRows K V H → ℂ := fun r =>
    if hr : jetWeight v r.2.1.tail < H then q ⟨r.1, ⟨r.2.1.tail, hr⟩⟩ else 0
  obtain ⟨P,hP,hq⟩ := hB H hH q'
  refine ⟨blowupFibrePolynomial m P, ?_, ?_⟩
  · intro d hd
    obtain ⟨e,he,rfl⟩ := blowupFibrePolynomial_support P d hd
    exact (htail e).trans (hP e he)
  · intro r
    have hr : jetWeight V (Finsupp.cons 0 r.2.1) < H := by
      unfold jetWeight
      rw [Fin.sum_univ_succ]
      simpa only [V, Fin.cons_zero, Fin.cons_succ, Finsupp.cons_zero, Finsupp.cons_succ,
        Nat.cast_zero, mul_zero, zero_add, jetWeight] using r.2.2
    rw [blowupFibrePolynomial_coeff]
    have h := hq ⟨r.1, ⟨Finsupp.cons 0 r.2.1,hr⟩⟩
    simpa only [q', Finsupp.tail_cons, dite_eq_left r.2.2] using h

#print axioms blowup_ordinary_interpolation_of_gap

end
end PiClose



