import AssemblyMarks

/-! Pull the auxiliary polynomial back to the product of the actual marked curves. -/
namespace PiClose.MarksCurve
open MvPowerSeries Filter
noncomputable section
variable {m K : ℕ} {E : Type*} [Field E] [Algebra ℂ E] [Algebra.EssFiniteType ℂ E]
variable (C : MarksCurve E m K) (p₀ : C.places)
    (S : ProductCoordinateBases (C.productX p₀))
    {x u : Fin m → ℚ} {κ w c β : ℚ} {a : Fin m → ℂ}

theorem ordinary_auxiliary_contact (hj : C.c = jetCentres a)
    (h : ProductGap m K x u c) (hβ : BasesOrdinaryBeta m K u c β)
    (hy : C.z 0 = 1) (hm : 0 < m) (hX : ∀ i, C.productX p₀ i ≠ 0) (hκ : 0 < κ) :
    ∃ N : ℚ, 0 < N ∧ ∃ P : MvPolynomial (Fin S.dim) ℂ, P ≠ 0 ∧
      (∀ b ∈ P.support, Finsupp.weight (fun j => x (S.lowIndex j)) b ≤ N) ∧
      ∀ (p : Fin S.dim → C.places) α,
        Finsupp.weight (fun k => (C.mu (productJetWeight κ x u) (p k))⁻¹) α < β*N →
        coeff α (MvPolynomial.aeval (fun j => C.ordinaryProductCoordinate p₀ S j p) P) = 0 := by
  have hI : coordinateSupport (C.productX p₀) = Finset.univ := by
    ext i
    simp [mem_coordinateSupport,hX]
  have hb := S.low_greedy
  have he := S.high_greedy
  rw [hI] at hb he
  have hd := S.dim_pos ⟨⟨0,hm⟩,hX _⟩
  have hJ := basesImageCentre_card_le hd (C.centre p₀).pos
  have hh := bases_ordinary_auxiliary h hβ hb he hX S.lowIndex S.highIndex hJ
  obtain ⟨N,hN,haux⟩ := positive_rat_cutoff hh
  obtain ⟨P,hn,hbound,hzero⟩ := haux
    (fun j => (ordinaryImageJet S.transition (C.imageCentre p₀ S a j)).toLinearMap)
  refine ⟨N,hN,P,hn,?_,?_⟩
  · intro b hb
    have he := hbound b hb
    rw [basesDegree_eq_weight] at he
    exact_mod_cast he
  intro p
  have hz := hzero (basesCentreSum (fun k => C.centre (p k)))
  simp only [AlgHom.toLinearMap_apply, C.imageCentre_eq p₀ S hj p] at hz
  exact contact_ordinary (fun k => C.mu (productJetWeight κ x u) (p k))
    (fun k => C.mu_pos _ (productJetWeight_pos hκ h) (p k))
    (fun i => u (S.highIndex i)*x (S.highIndex i))
    (fun i => mul_pos (bases_u_pos h _) (h.weight_pos _)) S.transition
    (fun k i => C.shiftedCentre p₀ (p k) (S.highIndex i))
    (fun k => C.seriesE p₀ S (p k)) (fun k => C.seriesB p₀ S (p k))
    (fun k => C.transition_expansion p₀ S (p k))
    (fun k => C.ordinary_contact_at p₀ S hy hκ h (p k)) P β N hz

theorem full_auxiliary_contact (hj : C.c = jetCentres a)
    (h : ProductGap m K x u c) (hf : ProductFullVolume m K x u w κ c)
    (hβ : BasesFullBeta m K u w κ c β) :
    ∃ N : ℚ, 0 < N ∧ ∃ P : MvPolynomial (Fin (S.dim+1)) ℂ, P ≠ 0 ∧
      (∀ b ∈ P.support, Finsupp.weight
        (Fin.cons (((S.dim+1:ℕ):ℚ)*w) (fun j => x (S.lowIndex j))) b ≤ N) ∧
      ∀ (p : Fin (S.dim+1) → C.places) α,
        Finsupp.weight (fun k => (C.mu (productJetWeight κ x u) (p k))⁻¹) α < β*N →
        coeff α (MvPolynomial.aeval (fun j => C.fullProductCoordinate p₀ S j p) P) = 0 := by
  have hJ := basesImageCentre_card_le (Nat.succ_pos S.dim) (C.centre p₀).pos
  have hh := bases_full_auxiliary h hf hβ S.low_greedy S.high_greedy
    (fun _ hi => mem_coordinateSupport.mp hi) S.lowIndex S.highIndex hJ
  obtain ⟨N,hN,haux⟩ := positive_rat_cutoff hh
  obtain ⟨P,hn,hbound,hzero⟩ := haux
    (fun j => (fullImageJet S.transition (C.imageCentre p₀ S a j)).toLinearMap)
  refine ⟨N,hN,P,hn,?_,?_⟩
  · intro b hb
    have he := hbound b hb
    rw [basesDegree_eq_weight] at he
    exact_mod_cast he
  intro p
  have hz := hzero (basesCentreSum (fun k => C.centre (p k)))
  simp only [AlgHom.toLinearMap_apply, C.imageCentre_eq p₀ S hj p] at hz
  have H := contact_full (fun k => C.mu (productJetWeight κ x u) (p k))
    (fun k => C.mu_pos _ (productJetWeight_pos hf.κ_pos h) (p k))
    _ (basesExtraWeight_pos h hf (coordinateSupport (C.productX p₀)))
    (fun i => u (S.highIndex i)*x (S.highIndex i))
    (fun i => mul_pos (bases_u_pos h _) (h.weight_pos _)) S.transition
    (fun k i => C.shiftedCentre p₀ (p k) (S.highIndex i))
    (fun k => C.seriesE p₀ S (p k)) (fun k => C.seriesB p₀ S (p k)) (fun k => C.seriesY (p k))
    (fun k => C.transition_expansion p₀ S (p k)) (fun k => C.constantCoeff_seriesY (p k))
    (fun k => C.extra_contact_at p₀ hf.κ_pos h (p k))
    (fun k i => C.full_contact_at p₀ hf.κ_pos h (p k) (S.highIndex i)) P β N hz
  have heq : (fun j => C.fullProductCoordinate p₀ S j p) =
      (Fin.cons (∏ k, (C.seriesY (p k)).toMvPowerSeries k)
        (fun j => ∑ k, (C.seriesB p₀ S (p k) j).toMvPowerSeries k) :
        Fin (S.dim+1) → MvPowerSeries (Fin (S.dim+1)) ℂ) := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j => rfl
  rw [heq]
  exact H

#print axioms ordinary_auxiliary_contact
#print axioms full_auxiliary_contact
end
end PiClose.MarksCurve
