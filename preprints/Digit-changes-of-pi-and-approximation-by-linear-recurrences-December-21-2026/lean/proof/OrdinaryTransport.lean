import OrdinaryCofinal
import MeanRpow

namespace PiClose
open Real Filter OAI.PiExponent
open scoped Topology BigOperators

noncomputable def ordinaryInitialMeanLimit (m t E : ℝ) : ℝ :=
  (1 + m * ordinaryLambdaO m t * (1 + E)) / (m + 2)

noncomputable def ordinaryAllowanceCoefficient (m t : ℝ) : ℝ :=
  ordinaryAf m *
    ((ordinaryK m t : ℝ) / (ordinaryKappa m t * (ordinaryU m t)^m))^(1 / (m + 1))

theorem ordinary_allowance_eq_meanSlope {m : ℕ} {t : ℝ}
    (h : OrdinaryRegular (m : ℝ) t) {w : ℚ} (hw : 0 < w) :
    ordinaryAllowance m t w = meanSlope m (ordinaryAllowanceCoefficient m t) w := by
  have hκ : 0 < ordinaryKappa (m : ℝ) t := zero_lt_one.trans_le h.kappa_large
  have hk : (0 : ℝ) < ordinaryK m t := by exact_mod_cast h.K_pos
  have hu := ordinary_U_pos h.m_pos.le (t := t)
  have hwp : (0 : ℝ) < w := by exact_mod_cast hw
  unfold ordinaryAllowance meanSlope ordinaryAllowanceCoefficient ordinaryLambda
  rw [show (ordinaryK m t : ℝ) * (w : ℝ) / (ordinaryKappa (m : ℝ) t * (ordinaryU (m : ℝ) t) ^ (m : ℝ)) =
    ((ordinaryK m t : ℝ) / (ordinaryKappa (m : ℝ) t * (ordinaryU (m : ℝ) t) ^ (m : ℝ))) * (w : ℝ)
    by ring]
  rw [Real.mul_rpow (by positivity) hwp.le, mul_assoc]

theorem ordinary_meanLimit_transport {m t E : ℝ} :
    ordinaryInitialMeanLimit m t E + (m + 1) / (m + 2) *
      (ordinaryAllowance m t (ordinaryK m t) - ordinaryAllowance m t (ordinaryKappa m t)) =
      ordinaryMeanLimit m t E := by
  unfold ordinaryInitialMeanLimit ordinaryMeanLimit ordinaryAllowance
  ring

/-- The initial-weight part of Proposition 17 for the Section 9 parameters. -/
def OrdinaryInitialMeanProvider : Prop :=
  ∀ {m : ℕ} {x : ℝ}, OrdinaryRegular (m : ℝ) (ordinaryT m x) →
    ∀ a : Fin m → ℚ, (∀ i, (m : ℝ)^2 ≤ log (a i).den) →
      let t := ordinaryT (m : ℝ) x
      let K := ordinaryK m t
      let r := fun i => approximatePeriod (a i).num (a i).den
      let X := fun i => ordinaryQHeight (a i)
      let v := fun i => ordinaryQU m x * X i
      let κ := ordinaryQKappa m x
      let J := meanFullJet (K := K) r
      MeanInterpolation (meanOrdinaryJet (K := K) r) v X (ordinaryAllowanceO m t) →
      MeanInterpolation J (Fin.cons κ v) (Fin.cons κ X) (ordinaryAllowance m t κ) →
      ∀ b : ∀ T : ℚ, MeanCutoffBasis J (Fin.cons κ v) (Fin.cons κ X) T,
        ∃ E : ℝ, 0 ≤ E ∧
          E ≤ exp 1 * (3 * log ((m : ℝ) + 1) / m) *
            max (3 * log ((m : ℝ) + 1) / m) |log (ordinaryLambdaO m t * ordinaryU m t)| ∧
          ∃ H : ℕ → ℚ, Tendsto (fun j => (H j : ℝ)) atTop atTop ∧
            ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
              meanDegree (b (H j)) ≤ ordinaryInitialMeanLimit m t E + η

theorem ordinary_minor_provider_of_product_and_initial
    (jetsO : OrdinaryProductInterpolation) (jetsF : FullProductInterpolation)
    (initial : OrdinaryInitialMeanProvider) : OrdinaryMinorProvider := by
  classical
  intro m x hx h a ha hheight hinc
  let t := ordinaryT (m : ℝ) x
  let K := ordinaryK m t
  let r := fun i => approximatePeriod (a i).num (a i).den
  let X := fun i => ordinaryQHeight (a i)
  let v := fun i => ordinaryQU m x * X i
  let κ := ordinaryQKappa m x
  let J := meanFullJet (K := K) r
  have hK := h.K_pos
  have hKQ : (0 : ℚ) < K := by exact_mod_cast hK
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hκreal : (κ : ℝ) = ordinaryKappa (m : ℝ) t := ordinary_cast_kappa m x
  have hκR : (0 : ℝ) < κ := by rw [hκreal]; exact zero_lt_one.trans_le h.kappa_large
  have hκ : 0 < κ := by exact_mod_cast hκR
  have hκKR : (κ : ℝ) ≤ K := by rw [hκreal]; exact h.kappa_lt_K.le
  have hκK : κ ≤ (K : ℚ) := by exact_mod_cast hκKR
  have hU : 0 < ordinaryQU m x := by
    have hu : (0 : ℝ) < ordinaryQU m x := by
      rw [ordinary_cast_U]
      exact ordinary_U_pos h.m_pos.le
    exact_mod_cast hu
  have hX (i : Fin m) : 0 < X i := by
    have hh : (0 : ℝ) < X i := (sq_pos_of_pos h.m_pos).trans_le
      ((hheight i).trans ((Nat.le_ceil _).trans_eq (ordinary_cast_height (a i)).symm))
    exact_mod_cast hh
  have hv (i : Fin m) : 0 < v i := mul_pos hU (hX i)
  have hvFull : ∀ i, 0 < (Fin.cons κ v : Fin (m+1) → ℚ) i := by
    intro i
    cases i using Fin.cases
    · simpa only [Fin.cons_zero] using hκ
    · simpa only [Fin.cons_succ] using hv _
  obtain ⟨ho, hF⟩ := ordinary_jet_interpolation_of_product jetsO jetsF hx h a ha hheight hinc
  have hwFull (w : Set.Icc κ (K : ℚ)) :
      ∀ i, 0 < (Fin.cases w.val X : Fin (m+1) → ℚ) i := by
    intro i
    cases i using Fin.cases
    · exact hκ.trans_le w.property.1
    · exact hX _
  let b (w : Set.Icc κ (K : ℚ)) : ∀ T : ℚ, MeanCutoffBasis J (Fin.cons κ v) (Fin.cases w.val X) T :=
    Classical.choice ((hF w.val w.property.1 w.property.2).exists_basis hvFull (hwFull w))
  let lo : Set.Icc κ (K : ℚ) := ⟨κ, le_rfl, hκK⟩
  let hi : Set.Icc κ (K : ℚ) := ⟨K, hκK, le_rfl⟩
  obtain ⟨E, hE, hEb, H, hH, hInit⟩ := initial h a hheight ho (hF κ le_rfl hκK) (b lo)
  have hC : 0 < ordinaryAllowanceCoefficient (m : ℝ) t := by
    have hp := ordinary_U_pos h.m_pos.le (t := t)
    have hκp : 0 < ordinaryKappa (m : ℝ) t := hκreal ▸ hκR
    unfold ordinaryAllowanceCoefficient ordinaryAf
    positivity
  have hF' (w : ℚ) (hκw : κ ≤ w) (hwK : w ≤ K) :
      MeanInterpolation J (Fin.cons κ v) (Fin.cases w X)
        (meanSlope m (ordinaryAllowanceCoefficient (m : ℝ) t) w) := by
    rw [← ordinary_allowance_eq_meanSlope h (hκ.trans_le hκw)]
    exact hF w hκw hwK
  have htport (η : ℝ) (hη : 0 < η) : ∀ᶠ j in atTop,
      meanDegree (b hi (H j)) - meanDegree (b lo (H j)) ≤
        ((m : ℝ) + 1) / ((m : ℝ) + 2) *
          (ordinaryAllowance m t K - ordinaryAllowance m t (ordinaryKappa m t)) + η := by
    have ht := meanDegree_transport_rpow (H := H) hκ hκK b hH hK hX hvFull hC hF' hη
    rw [← ordinary_allowance_eq_meanSlope h hKQ, ← ordinary_allowance_eq_meanSlope h hκ,
      hκreal] at ht
    simpa only [hi, lo, Rat.cast_natCast] using ht
  have hMean (η : ℝ) (hη : 0 < η) : ∀ᶠ j in atTop,
      meanDegree (b hi (H j)) ≤ ordinaryMeanLimit (m : ℝ) t E + η := by
    filter_upwards [hInit (η/2) (half_pos hη), htport (η/2) (half_pos hη)] with j hj₁ hj₂
    have he := ordinary_meanLimit_transport (m := (m : ℝ)) (t := t) (E := E)
    change meanDegree (b lo (H j)) ≤ ordinaryInitialMeanLimit (m : ℝ) t E + η / 2 at hj₁
    linarith only [hj₁, hj₂, he]
  exact ordinary_cofinal_of_mean_sequence h a hheight H hH (b hi)
    (hF K hκK le_rfl) E hE hEb hMean

theorem ordinary_rational_count_of_product_and_initial
    (jetsO : OrdinaryProductInterpolation) (jetsF : FullProductInterpolation)
    (initial : OrdinaryInitialMeanProvider) {C : ℝ} (hC : 4 < C) :
    ∀ᶠ ε : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0, (OrdinarySet ε).Finite ∧
      ((OrdinarySet ε).ncard : ℝ) ≤ C * ordinaryScale ε :=
  ordinary_rational_count_of_cofinal (ordinary_minor_provider_of_product_and_initial jetsO jetsF initial) hC

#print axioms ordinary_rational_count_of_product_and_initial

end PiClose
