import JoinedComparison
import MeanWeight

open scoped BigOperators Topology
open Filter OAI.PiExponent

namespace PiClose

theorem joinedColumnMean_eq_meanDegree {m K : ℕ} {κ H w₀ : ℚ} {v x : Fin m → ℚ}
    {r : Fin m → ℂ} (hκ : 0 < κ) (hv : ∀ i, 0 < v i)
    (b : MeanCutoffBasis (meanFullJet (K := K) r) (Fin.cons κ v) (Fin.cons w₀ x) H) :
    joinedColumnMean (w₀ : ℝ) (fun i => (x i : ℝ)) (upperMeanSelection hκ hv b) =
      meanDegree b := by
  classical
  let : Fintype (JetRows K (Fin.cons κ v) H) :=
    meanJetRowsFintype _ (fun i => by cases i using Fin.cases <;> simp_all) H
  let e := (upperMeanRowEquiv hκ hv).trans b.rowEquiv
  have hc : upperRowCount K (κ : ℝ) (fun i => (v i : ℝ)) (H : ℝ) = b.columns.card := by
    unfold upperRowCount
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  have hs := Equiv.sum_comp e (fun a : b.columns => (jetWeight (Fin.cons w₀ x) a.val.exponent : ℝ))
  rw [Finset.sum_coe_sort b.columns (fun a => (jetWeight (Fin.cons w₀ x) a.exponent : ℝ))] at hs
  unfold joinedColumnMean lowerMeanColumn lowerScale meanDegree
  rw [hc, ← hs, mul_comm (H : ℝ)]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [upper_castJetWeight, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, lowerWeight]
  rfl

theorem upperMeanYCost_eq_meanPower {m K : ℕ} {κ H w₀ : ℚ} {v x : Fin m → ℚ}
    {r : Fin m → ℂ} (hκ : 0 < κ) (hv : ∀ i, 0 < v i)
    (b : MeanCutoffBasis (meanFullJet (K := K) r) (Fin.cons κ v) (Fin.cons w₀ x) H) :
    upperMeanYCost (w₀ : ℝ) (upperMeanSelection hκ hv b) = meanPower b 0 := by
  classical
  let : Fintype (JetRows K (Fin.cons κ v) H) :=
    meanJetRowsFintype _ (fun i => by cases i using Fin.cases <;> simp_all) H
  rw [upperMeanYCost_eq_sum_columns]
  simp only [meanPower, Fin.cons_zero, Nat.cast_sum, mul_comm (H : ℝ)]

theorem joined_cofinal_of_mean_sequence {ι : Type*} {l : Filter ι} [l.NeBot]
    {m K : ℕ} {κ w₀ : ℚ} {v x : Fin m → ℚ} {r : Fin m → ℂ} {J G₀ P₀ : ℝ}
    (hκ : 0 < κ) (hv : ∀ i, 0 < v i) (H : ι → ℚ)
    (b : ∀ j, MeanCutoffBasis (meanFullJet (K := K) r) (Fin.cons κ v) (Fin.cons w₀ x) (H j))
    (hH : Tendsto (fun j => (H j : ℝ)) l atTop)
    (hdet : ∀ᶠ j in l,
      letI := meanJetRowsFintype (K := K) (Fin.cons κ v)
        (fun i => by cases i using Fin.cases <;> simp_all) (H j)
      (b j).matrix.det ≠ 0)
    (hcap : ∀ᶠ j in l, ∀ a ∈ (b j).columns,
      (jetWeight (Fin.cons w₀ x) a.exponent : ℝ) ≤ J * (H j : ℝ))
    (hG : ∀ η : ℝ, 0 < η → ∀ᶠ j in l, meanDegree (b j) ≤ G₀ + η)
    (hP : ∀ η : ℝ, 0 < η → ∀ᶠ j in l, meanPower (b j) 0 ≤ P₀ + η) :
    JoinedCofinalMinors K (κ : ℝ) (w₀ : ℝ) (fun i => (v i : ℝ)) (fun i => (x i : ℝ))
      r J G₀ P₀ := by
  classical
  intro η hη T
  have ht := hH.eventually (eventually_ge_atTop T)
  have he := (((hdet.and hcap).and (hG η hη)).and (hP η hη)).and ht
  obtain ⟨j, ⟨⟨⟨⟨hn, hd⟩, hg⟩, hp⟩, hj⟩⟩ := he.exists
  refine ⟨(H j : ℝ), hj, upperMeanSelection hκ hv (b j), ?_, ?_, ?_, ?_⟩
  · let : Fintype (JetRows K (Fin.cons κ v) (H j)) :=
      meanJetRowsFintype _ (fun i => by cases i using Fin.cases <;> simp_all) _
    rw [upperMinor_det_eq_mean]
    exact hn
  · intro k
    have h := hd _ ((b j).rowEquiv (upperMeanRowEquiv hκ hv k)).property
    simpa only [upper_castJetWeight, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ, upperMeanSelection] using h
  · rw [joinedColumnMean_eq_meanDegree]
    exact hg
  · rw [upperMeanYCost_eq_meanPower]
    exact hp

#print axioms joined_cofinal_of_mean_sequence

end PiClose
