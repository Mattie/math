import MeanInterpolation
import OAI.NumberTheory.PiExponent.Jets.OrdinaryJetDerivatives

namespace PiClose

noncomputable section

open scoped BigOperators
open MvPolynomial

variable {n K : ℕ} {v w : Fin n → ℚ}

/-- Differentiating lowers the leading exponent by one and the vanishing allowance by v i. -/
theorem ordinaryLeadingRelation_derivative {a : Fin n → ℂ} {H : ℚ}
    {d : MeanExp w} (i : Fin n)
    (h : MeanLeadingRelation (meanOrdinaryJet (K := K) a) v H
      (d + MeanExp.ofExponent (Finsupp.single i 1))) :
    MeanLeadingRelation (meanOrdinaryJet (K := K) a) v (H - v i) d := by
  classical
  obtain ⟨p, hp, hv⟩ := h
  let z : ℂ := d.exponent i + 1
  have hz : z ≠ 0 := by
    dsimp [z]
    exact_mod_cast Nat.succ_ne_zero (d.exponent i)
  refine ⟨z⁻¹ • MvPolynomial.pderiv i p, ⟨?_, ?_⟩, ?_⟩
  · rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_pderiv]
    rw [show p.coeff (d.exponent + Finsupp.single i 1) = 1 from hp.coeff]
    simpa only [smul_eq_mul, one_mul, z] using inv_mul_cancel₀ hz
  · intro e he
    have hne := MvPolynomial.mem_support_iff.mp he
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_pderiv] at hne
    have hpe : e + Finsupp.single i 1 ∈ p.support := by
      apply MvPolynomial.mem_support_iff.mpr
      intro hh
      simp [hh] at hne
    have hle := hp.support _ hpe
    by_contra! hlt
    exact hle.not_gt (MeanExp.add_lt_add_right hlt (MeanExp.ofExponent (Finsupp.single i 1)))
  · intro j e he
    rw [show meanOrdinaryJet a j (z⁻¹ • MvPolynomial.pderiv i p) =
        z⁻¹ • meanOrdinaryJet a j (MvPolynomial.pderiv i p) from
      (meanOrdinaryJet a j).toLinearMap.map_smul _ _,
      map_smul]
    change z⁻¹ • MvPowerSeries.coeff e
      (OAI.PiExponent.OrdinaryAuxiliaryJet.formalJet (jetCentres a j) (MvPolynomial.pderiv i p)) = 0
    rw [OAI.PiExponent.OrdinaryAuxiliaryJet.formalJet_pderiv, MvPowerSeries.coeff_pderiv]
    have he' : jetWeight v (e + Finsupp.single i 1) < H := by
      rw [jetWeight_add, jetWeight_single, Nat.cast_one, mul_one]
      linarith
    have hz' := hv j _ he'
    change MvPowerSeries.coeff (e + Finsupp.single i 1)
      (OAI.PiExponent.OrdinaryAuxiliaryJet.formalJet (jetCentres a j) p) = 0 at hz'
    rw [hz']
    simp

theorem ordinaryLeadingRelation_iterated_derivative {a : Fin n → ℂ} {H : ℚ}
    {d : MeanExp w} (i : Fin n) (r : ℕ)
    (h : MeanLeadingRelation (meanOrdinaryJet (K := K) a) v H
      (d + MeanExp.ofExponent (Finsupp.single i r))) :
    MeanLeadingRelation (meanOrdinaryJet (K := K) a) v (H - v i * r) d := by
  induction r generalizing H with
  | zero =>
    have he : d + (MeanExp.ofExponent (Finsupp.single i 0) : MeanExp w) = d := by
      have hh : d.exponent + Finsupp.single i 0 = d.exponent := by simp
      exact hh
    rw [he] at h
    simpa using h
  | succ r ih =>
    have h' : MeanLeadingRelation (meanOrdinaryJet (K := K) a) v H
        ((d + MeanExp.ofExponent (Finsupp.single i r)) +
          MeanExp.ofExponent (Finsupp.single i 1)) := by
      convert h using 1
      have hh : d.exponent + Finsupp.single i r + Finsupp.single i 1 =
          d.exponent + Finsupp.single i (r + 1) := by rw [Finsupp.single_add, add_assoc]
      exact hh
    have hh := ih (ordinaryLeadingRelation_derivative i h')
    have he : H - v i - v i * r = H - v i * (r + 1 : ℕ) := by push_cast; ring
    rwa [he] at hh

@[simp] theorem meanJetWeight_zero : jetWeight v 0 = 0 := by simp [jetWeight]

theorem meanExp_zero_le (hw : ∀ i, 0 < w i) (d : MeanExp w) :
    (MeanExp.ofExponent 0 : MeanExp w) ≤ d := by
  by_cases h : d.exponent = 0
  · exact le_of_eq h.symm
  · apply le_of_lt
    apply MeanExp.lt_iff.mpr
    left
    have he : ∃ i, d.exponent i ≠ 0 := by
      by_contra! he
      exact h (Finsupp.ext he)
    obtain ⟨i, hi⟩ := he
    rw [show (MeanExp.ofExponent (w := w) 0).exponent = 0 from rfl, meanJetWeight_zero]
    apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun j => w j * (d.exponent j : ℚ))
      (fun j _ => mul_nonneg (hw j).le (Nat.cast_nonneg _)) (Finset.mem_univ i))
    exact mul_pos (hw i) (by exact_mod_cast Nat.pos_of_ne_zero hi)

theorem ordinaryLeadingRelation_zero_le {a : Fin n → ℂ} (hK : 0 < K)
    (hw : ∀ i, 0 < w i) {H : ℚ}
    (h : MeanLeadingRelation (meanOrdinaryJet (K := K) a) v H (MeanExp.ofExponent (w := w) 0)) :
    H ≤ 0 := by
  obtain ⟨p, hp, hv⟩ := h
  have hp1 : p = 1 := by
    ext d
    by_cases hd : d = 0
    · subst d
      simpa [MvPolynomial.coeff_one, MeanExp.exponent, MeanExp.ofExponent] using hp.coeff
    · have hpn : d ∉ p.support := fun hmem =>
        hd (congrArg MeanExp.exponent
          (le_antisymm (hp.support d hmem) (meanExp_zero_le hw (MeanExp.ofExponent d))))
      simp [MvPolynomial.coeff_one, Ne.symm hd, notMem_support_iff.mp hpn]
  by_contra! hH
  have he := hv ⟨0, hK⟩ 0 (by simpa using hH)
  simp [hp1] at he

end

end PiClose


