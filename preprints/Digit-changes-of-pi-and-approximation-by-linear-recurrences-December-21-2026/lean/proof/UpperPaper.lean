import UpperMinor

open scoped BigOperators Topology
open Filter OAI.PiExponent

namespace PiClose

noncomputable def upperRoundedWeights {m : ℕ} (q : Fin m → ℕ) (i : Fin m) : ℝ :=
  ⌈Real.log (q i)⌉₊

noncomputable def upperVolumeRatio {m : ℕ} (K : ℕ) (κ w₀ : ℝ) (x v : Fin m → ℝ) : ℝ :=
  (K : ℝ) * (w₀ / κ) * ∏ i, (x i / v i)

theorem upperQuadraticConstant_eq_paper {m K : ℕ} {κ w₀ A c : ℝ}
    {v x ν : Fin m → ℝ} (hK : 0 < K) (hκ : 0 < κ) (hw₀ : 0 < w₀)
    (hv : ∀ i, 0 < v i) (hx : ∀ i, 0 < x i) (hν : ∀ i, 0 < ν i) (hc : 0 < c) :
    upperQuadraticConstant K κ v (fun i => ν i * x i) A c =
      w₀ * A ^ (m + 2) /
        (2 * c * upperVolumeRatio K κ w₀ x v * (m + 2) * ∏ i, ν i) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hv' : 0 < ∏ i, v i := Finset.prod_pos (fun i _ => hv i)
  have hx' : 0 < ∏ i, x i := Finset.prod_pos (fun i _ => hx i)
  have hν' : 0 < ∏ i, ν i := Finset.prod_pos (fun i _ => hν i)
  unfold upperQuadraticConstant upperVolumeRatio
  rw [Finset.prod_mul_distrib, Finset.prod_div_distrib]
  field_simp

theorem upperApproximation_error {m K : ℕ} (hK : 0 < K)
    (p : Fin m → ℤ) (q : Fin m → ℕ) (ν : Fin m → ℝ) (νmax : ℝ)
    (hq : ∀ i, 1 ≤ q i) (hν : ∀ i, 0 ≤ ν i) (hνmax : ∀ i, ν i ≤ νmax)
    (happrox : ∀ i, |Real.pi - (p i : ℝ) / q i| ≤ (q i : ℝ) ^ (-ν i))
    (j : Fin K) (i : Fin m) :
    ‖(j.val : ℂ) * (approximatePeriod (p i) (q i) - periodDirection)‖ ≤
      Real.exp (Real.log (4 * (K : ℝ)) + νmax - Real.log 2 - ν i * upperRoundedWeights q i) := by
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have hb := norm_center_error_exp (ν i) (hν i) (hq i) j.isLt.le (happrox i)
  refine hb.trans ?_
  have hlog : Real.log (4 * (K : ℝ)) - Real.log 2 = Real.log (2 * (K : ℝ)) := by
    rw [← Real.log_div (by positivity : (4 * (K : ℝ)) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    ring
  rw [show 2 * (K : ℝ) = Real.exp (Real.log (2 * (K : ℝ))) by rw [Real.exp_log (by positivity)],
    ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change _ ≤ Real.log (4 * (K : ℝ)) + νmax - Real.log 2 - ν i * (⌈Real.log (q i)⌉₊ : ℝ)
  linarith only [hlog, hνmax i]

/-- The same full-row minor at every admissible radius. The product of the
precision exponents is the manuscript's `V^m`. -/
theorem paper_analytic_radius {m K : ℕ} {κ w₀ J A xmin νmax : ℝ}
    (p : Fin m → ℤ) (q : Fin m → ℕ) (ν v : Fin m → ℝ) (R : NNReal)
    (hK : 0 < K) (hκ : 0 < κ) (hv : ∀ i, 0 < v i)
    (hw₀ : 0 < w₀) (hJ : 0 < J) (hA : 0 < A)
    (hR : 16 * (K : ℝ) < R) (hxmin : 0 < xmin)
    (hx : ∀ i, xmin ≤ upperRoundedWeights q i)
    (hq : ∀ i, 1 ≤ q i) (hν : ∀ i, 0 < ν i) (hνmax0 : 0 ≤ νmax)
    (hνmax : ∀ i, ν i ≤ νmax)
    (happrox : ∀ i, |Real.pi - (p i : ℝ) / q i| ≤ (q i : ℝ) ^ (-ν i))
    {ε : ℝ} (hε : 0 < ε) :
    let x := upperRoundedWeights q
    let w := fun i => ν i * x i
    let r := fun i => approximatePeriod (p i) (q i)
    let c := radiusCollisionCost R K
    ∀ᶠ H : ℝ in atTop, ∀ a : UpperRows K κ v H → Fin (m + 1) →₀ ℕ,
      (∀ k, w₀ * a k 0 + (∑ i, x i * (a k i.succ : ℝ)) ≤ J * H) →
      (upperMinor r a).det ≠ 0 →
      upperNormalizedLog r a ≤
        -A + upperWeightedRowMean K κ H v w + ((R : ℝ) / w₀) * upperMeanYCost w₀ a +
        J * (Real.log (8 * (K : ℝ) * R) + νmax) / xmin +
        w₀ * A ^ (m + 2) / (2 * c * upperVolumeRatio K κ w₀ x v * (m + 2) * ∏ i, ν i) +
        Real.log 2 / (κ * (m + 2)) + ε := by
  dsimp only
  let x := upperRoundedWeights q
  let r := fun i => approximatePeriod (p i) (q i)
  let E := Real.log (4 * (K : ℝ)) + νmax
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hx' (i : Fin m) : 0 < x i := hxmin.trans_le (hx i)
  have hE : Real.log 2 ≤ E := by
    have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show 2 ≤ 4 * (K : ℝ) by linarith)
    unfold E
    linarith
  have hb := upperMinor_eventually (A := A) (w₀ := w₀) (x := x) (w := fun i => ν i * x i)
    r R hK hκ hv hw₀ hJ hA hR hxmin hx (fun i => mul_pos (hν i) (hx' i)) hE
    (upperApproximation_error hK p q ν νmax hq (fun i => (hν i).le) hνmax happrox) hε
  have hlog : E + Real.log (2 * (R : ℝ)) = Real.log (8 * (K : ℝ) * R) + νmax := by
    unfold E
    rw [add_right_comm, ← Real.log_mul (by positivity : (4 * (K : ℝ)) ≠ 0)
      (by positivity : (2 * (R : ℝ)) ≠ 0)]
    congr 2
    ring
  rw [hlog, upperQuadraticConstant_eq_paper hK hκ hw₀ hv hx' hν
    (radiusCollisionCost_pos hK hR)] at hb
  exact hb

theorem paper_fixed_radius_collision {K : ℕ} (hK : 0 < K) :
    radiusCollisionCost (32 * (K : ℝ)) K = Real.log 2 / 2 := by
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  unfold radiusCollisionCost
  congr 2
  field_simp
  ring

/-- Equation (anupper) from Section 3, with the cutoff error written as an
arbitrary eventual tolerance. -/
theorem paper_anupper {m K : ℕ} {κ w₀ J A xmin νmax : ℝ}
    (p : Fin m → ℤ) (q : Fin m → ℕ) (ν v : Fin m → ℝ)
    (hK : 0 < K) (hκ : 0 < κ) (hv : ∀ i, 0 < v i)
    (hw₀ : 0 < w₀) (hJ : 0 < J) (hA : 0 < A)
    (hxmin : 0 < xmin) (hx : ∀ i, xmin ≤ upperRoundedWeights q i)
    (hq : ∀ i, 1 ≤ q i) (hν : ∀ i, 0 < ν i) (hνmax0 : 0 ≤ νmax)
    (hνmax : ∀ i, ν i ≤ νmax)
    (happrox : ∀ i, |Real.pi - (p i : ℝ) / q i| ≤ (q i : ℝ) ^ (-ν i))
    {ε : ℝ} (hε : 0 < ε) :
    let x := upperRoundedWeights q
    let w := fun i => ν i * x i
    let r := fun i => approximatePeriod (p i) (q i)
    ∀ᶠ H : ℝ in atTop, ∀ a : UpperRows K κ v H → Fin (m + 1) →₀ ℕ,
      (∀ k, w₀ * a k 0 + (∑ i, x i * (a k i.succ : ℝ)) ≤ J * H) →
      (upperMinor r a).det ≠ 0 →
      upperNormalizedLog r a ≤
        -A + upperWeightedRowMean K κ H v w + (32 * ((K : ℝ) / w₀)) * upperMeanYCost w₀ a +
        J * (Real.log (256 * (K : ℝ) ^ 2) + νmax) / xmin +
        w₀ * A ^ (m + 2) /
          (2 * (Real.log 2 / 2) * upperVolumeRatio K κ w₀ x v * (m + 2) * ∏ i, ν i) +
        Real.log 2 / (κ * (m + 2)) + ε := by
  let R : NNReal := 32 * (K : NNReal)
  have hR : (R : ℝ) = 32 * (K : ℝ) := by simp [R]
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have hrad : 16 * (K : ℝ) < R := by rw [hR]; linarith
  have hb := paper_analytic_radius (w₀ := w₀) (J := J) (A := A) p q ν v R hK hκ hv
    hw₀ hJ hA hrad hxmin hx hq hν hνmax0 hνmax happrox hε
  dsimp only at hb
  have hdegree : (R : ℝ) / w₀ = 32 * ((K : ℝ) / w₀) := by rw [hR]; ring
  have hlog : 8 * (K : ℝ) * R = 256 * (K : ℝ) ^ 2 := by rw [hR]; ring
  rw [hdegree, hlog, hR, paper_fixed_radius_collision hK] at hb
  exact hb

/-- The large-circle estimate of Section 8 with the final longitudinal
degree weight `w₀`, column cap `2 H`, and volume ratio one. -/
theorem paper_large_circle {m K : ℕ} {κ w₀ A xmin νmax : ℝ}
    (p : Fin m → ℤ) (q : Fin m → ℕ) (ν v : Fin m → ℝ)
    (hm : 0 < m) (hK : 0 < K) (hκ : 0 < κ) (hv : ∀ i, 0 < v i)
    (hw₀ : 0 < w₀) (hA : 0 < A)
    (hR : 16 * (K : ℝ) < w₀ / m)
    (hxmin : 0 < xmin) (hx : ∀ i, xmin ≤ upperRoundedWeights q i)
    (hvol : upperVolumeRatio K κ w₀ (upperRoundedWeights q) v = 1)
    (hq : ∀ i, 1 ≤ q i) (hν : ∀ i, 0 < ν i) (hνmax0 : 0 ≤ νmax)
    (hνmax : ∀ i, ν i ≤ νmax)
    (happrox : ∀ i, |Real.pi - (p i : ℝ) / q i| ≤ (q i : ℝ) ^ (-ν i))
    {ε : ℝ} (hε : 0 < ε) :
    let x := upperRoundedWeights q
    let w := fun i => ν i * x i
    let r := fun i => approximatePeriod (p i) (q i)
    let R := w₀ / (m : ℝ)
    let c := radiusCollisionCost R K
    ∀ᶠ H : ℝ in atTop, ∀ a : UpperRows K κ v H → Fin (m + 1) →₀ ℕ,
      (∀ k, w₀ * a k 0 + (∑ i, x i * (a k i.succ : ℝ)) ≤ 2 * H) →
      (upperMinor r a).det ≠ 0 →
      upperNormalizedLog r a ≤
        -A + upperWeightedRowMean K κ H v w + upperMeanYCost w₀ a / (m : ℝ) +
        2 * (Real.log (8 * (K : ℝ) * R) + νmax) / xmin +
        w₀ * A ^ (m + 2) / (2 * c * (m + 2) * ∏ i, ν i) +
        Real.log 2 / (κ * (m + 2)) + ε := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let R : NNReal := ⟨w₀ / (m : ℝ), by positivity⟩
  have hR' : (R : ℝ) = w₀ / (m : ℝ) := rfl
  have hb := paper_analytic_radius (w₀ := w₀) (J := 2) (A := A) p q ν v R hK hκ hv
    hw₀ (by norm_num) hA (by rwa [hR']) hxmin hx hq hν hνmax0 hνmax happrox hε
  dsimp only at hb
  rw [hvol, mul_one, hR'] at hb
  have hr : w₀ / (m : ℝ) / w₀ = (1 : ℝ) / m := by field_simp
  simp_rw [hr, one_div, inv_mul_eq_div] at hb
  exact hb

end PiClose
