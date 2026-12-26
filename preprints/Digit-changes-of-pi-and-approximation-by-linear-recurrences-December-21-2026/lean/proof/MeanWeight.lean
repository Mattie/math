import MeanPowerLimit

namespace PiClose

noncomputable section

open scoped BigOperators Topology
open Filter

variable {m K : ℕ} {v : Fin (m + 1) → ℚ}
  {J : Fin K → MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] MvPowerSeries (Fin (m + 1)) ℂ}

def meanDegree {n : ℕ} {v w : Fin n → ℚ}
    {J : Fin K → MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPowerSeries (Fin n) ℂ}
    {H : ℚ} (b : MeanCutoffBasis J v w H) : ℝ :=
  (∑ a ∈ b.columns, (jetWeight w a.exponent : ℝ)) / ((H : ℝ) * b.columns.card)

def meanPower {n : ℕ} {v w : Fin n → ℚ}
    {J : Fin K → MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPowerSeries (Fin n) ℂ}
    {H : ℚ} (b : MeanCutoffBasis J v w H) (i : Fin n) : ℝ :=
  (w i : ℝ) * (∑ a ∈ b.columns, a.exponent i : ℕ) / ((H : ℝ) * b.columns.card)

theorem meanPower_eventually_le_basis {n : ℕ} {K : ℕ} {v w : Fin n → ℚ}
    {J : Fin K → MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPowerSeries (Fin n) ℂ}
    {L : Type*} {l : Filter L} {H : L → ℚ} {B c : ℚ}
    (b : ∀ T : ℚ, MeanCutoffBasis J v w T)
    (hw : ∀ j, 0 < w j) (hv : ∀ j, 0 < v j) (hc : 0 < c)
    (hK : 0 < K) (hH : Tendsto (fun j => (H j : ℝ)) l atTop)
    (i : Fin n) (h : ∀ T : ℚ, 0 ≤ T → ∀ q : JetRows K v T → ℂ, ∃ p,
      (∀ a ∈ p.support, jetWeight w a ≤ c * T + B) ∧ meanJetEval J p = q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in l, meanPower (b (H j)) i ≤ (c : ℝ) / (n + 1 : ℝ) + ε := by
  filter_upwards [meanPower_eventually_le b hw hv hc hK hH i h hε] with j hj
  let := meanJetRowsFintype (K := K) v hv (H j)
  simpa only [meanPower, (b (H j)).columns_card, meanRowCount] using hj

theorem meanDegree_weight_step {x : Fin m → ℚ} {u u' H : ℚ}
    (b : MeanCutoffBasis J v (Fin.cases u x) H)
    (b' : MeanCutoffBasis J v (Fin.cases u' x) H) (hu : 0 < u) (hH : 0 ≤ H) :
    meanDegree b' - meanDegree b ≤ ((u' : ℝ) - (u : ℝ)) / (u : ℝ) * meanPower b 0 := by
  classical
  let s : Finset (MeanExp (Fin.cases u' x)) := b.columns
  have hc0 : b.columns.card = b'.columns.card := by
    simpa using Fintype.card_congr (b.rowEquiv.symm.trans b'.rowEquiv)
  have hc : s.card = b'.columns.card := hc0
  have hi : LinearIndepOn ℂ (meanJetColumn (v := v) (H := H) J)
      (s : Set (MeanExp (Fin.cases u' x))) := b.indep
  have hsum := b'.sum_le s hc hi
  have hsumR : (∑ a ∈ b'.columns, (jetWeight (Fin.cases u' x) a.exponent : ℝ)) ≤
      ∑ a ∈ s, (jetWeight (Fin.cases u' x) a.exponent : ℝ) := by
    exact_mod_cast hsum
  have hw (a : MeanExp (Fin.cases u x)) :
      (jetWeight (Fin.cases u' x) a.exponent : ℝ) -
        (jetWeight (Fin.cases u x) a.exponent : ℝ) =
          ((u' : ℝ) - (u : ℝ)) * a.exponent 0 := by
    simp only [jetWeight, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
      Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
    ring
  have hh : (∑ a ∈ s, (jetWeight (Fin.cases u' x) a.exponent : ℝ)) -
      (∑ a ∈ b.columns, (jetWeight (Fin.cases u x) a.exponent : ℝ)) =
      ((u' : ℝ) - (u : ℝ)) * (∑ a ∈ b.columns, a.exponent 0 : ℕ) := by
    change (∑ a ∈ b.columns, (jetWeight (Fin.cases u' x) a.exponent : ℝ)) - _ = _
    rw [← Finset.sum_sub_distrib, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => hw a)
  have hA : (0 : ℝ) ≤ (H : ℝ) * b.columns.card :=
    mul_nonneg (by exact_mod_cast hH) (Nat.cast_nonneg _)

  unfold meanDegree meanPower
  rw [← hc, show s.card = b.columns.card from rfl, ← sub_div]
  refine (div_le_div_of_nonneg_right (sub_le_sub_right hsumR _) hA).trans_eq ?_
  rw [hh]
  simp only [Fin.cases_zero]
  generalize (H : ℝ) * b.columns.card = D
  have hu' : (u : ℝ) ≠ 0 := by exact_mod_cast hu.ne'
  by_cases hD : D = 0
  · simp [hD]
  · field_simp

end

end PiClose



