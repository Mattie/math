import AssemblyTrialSpan
import MeanWeight
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

namespace PiClose

open scoped BigOperators
open Set Submodule

noncomputable section

variable {m K : ℕ} {a : Fin m → ℂ} {v x : Fin m → ℚ}

theorem meanTrial_indep
    (bo : ∀ H : ℚ, MeanCutoffBasis (meanOrdinaryJet (K := K) a) v x H)
    (hv : ∀ i, 0 < v i) {κ H : ℚ} (hκ : 0 < κ)
    [Fintype (JetRows K (Fin.cases κ v) H)] :
    LinearIndepOn ℂ
      (meanJetColumn (v := Fin.cases κ v) (w := Fin.cases κ x) (H := H) (meanFullJet (K := K) a))
      (meanTrialFinset bo κ H : Set (MeanExp (Fin.cases κ x))) := by
  let T := meanTrialFinset bo κ H
  let f := meanJetColumn (v := Fin.cases κ v) (w := Fin.cases κ x) (H := H) (meanFullJet (K := K) a)
  change LinearIndependent ℂ (fun j : ↥T => f j.1)
  have hT : T.card = Fintype.card (JetRows K (Fin.cases κ v) H) := meanTrialFinset_card bo κ H
  have ht := meanTrial_span_top bo hv hκ (H := H)
  have hspan : span ℂ (Set.range (fun j : ↥T => f j.1)) = ⊤ := by
    change columnSpan (K := ℂ) f T = ⊤ at ht
    rw [columnSpan] at ht
    convert ht using 2
    ext y
    exact ⟨fun ⟨j, hj⟩ => ⟨j.1, j.2, hj⟩, fun ⟨j, hj, hy⟩ => ⟨⟨j, hj⟩, hy⟩⟩
  apply linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge
  rw [Fintype.card_coe, hT, Module.finrank_fintype_fun_eq_card]

theorem meanTrial_cost
    (bo : ∀ H : ℚ, MeanCutoffBasis (meanOrdinaryJet (K := K) a) v x H)
    (hv : ∀ i, 0 < v i) {κ H : ℚ} (hκ : 0 < κ)
    [Fintype (JetRows K (Fin.cases κ v) H)]
    (bf : MeanCutoffBasis (meanFullJet (K := K) a) (Fin.cases κ v) (Fin.cases κ x) H) :
    (∑ i ∈ bf.columns, jetWeight (Fin.cases κ x) i.exponent) ≤
      ∑ i ∈ meanTrialFinset bo κ H, jetWeight (Fin.cases κ x) i.exponent := by
  apply bf.sum_le (meanTrialFinset bo κ H)
  · rw [meanTrialFinset_card, bf.columns_card]
  · exact meanTrial_indep bo hv hκ

theorem meanTrial_normalized_cost
    (bo : ∀ H : ℚ, MeanCutoffBasis (meanOrdinaryJet (K := K) a) v x H)
    (hv : ∀ i, 0 < v i) (hx : ∀ i, 0 ≤ x i) {κ H : ℚ} (hκ : 0 < κ)
    [Fintype (JetRows K (Fin.cases κ v) H)]
    (bf : MeanCutoffBasis (meanFullJet (K := K) a) (Fin.cases κ v) (Fin.cases κ x) H) :
    ((H : ℝ) * (bf.columns.card : ℝ)) * meanDegree bf ≤
      ∑ i ∈ meanTrialFinset bo κ H, (jetWeight (Fin.cases κ x) i.exponent : ℝ) := by
  by_cases hd : ((H : ℝ) * (bf.columns.card : ℝ)) = 0
  · rw [hd, zero_mul]
    apply Finset.sum_nonneg
    intro i _
    apply Rat.cast_nonneg.mpr
    apply Finset.sum_nonneg
    intro j _
    have hj : 0 ≤ (Fin.cases κ x : Fin (m + 1) → ℚ) j := by
      cases j using Fin.cases
      · exact hκ.le
      · exact hx _
    exact mul_nonneg hj (by positivity)
  · rw [meanDegree, mul_div_cancel₀ _ hd]
    exact_mod_cast meanTrial_cost bo hv hκ bf

#print axioms meanTrial_normalized_cost

end

end PiClose


