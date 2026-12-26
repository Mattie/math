import UpperCutoff
import UpperJetBridge

open scoped BigOperators Topology
open Filter OAI.PiExponent OAI.PiExponent.MatrixTranslation

namespace PiClose

noncomputable def upperMinor {m K : ℕ} {κ H : ℝ} {v : Fin m → ℝ}
    (r : Fin m → ℂ) (a : UpperRows K κ v H → Fin (m + 1) →₀ ℕ) :
    Matrix (UpperRows K κ v H) (UpperRows K κ v H) ℂ :=
  fun i k => fullPeriodEntry r i.1.val (i.2.1 0) (a k 0)
    (InterpolationMatrix.exponentVector (fun u => i.2.1 u.succ)) (fun u => a k u.succ)

theorem upperMinor_apply_fullJetCoeff {m K : ℕ} {κ H : ℝ} {v : Fin m → ℝ}
    (r : Fin m → ℂ) (a : UpperRows K κ v H → Fin (m + 1) →₀ ℕ)
    (i k : UpperRows K κ v H) :
    upperMinor r a i k =
      fullJetCoeff r i.1 (InterpolationMatrix.exponentVector i.2.1)
        (MvPolynomial.monomial (a k) 1) := by
  simpa only [upperMinor, FormalMatrixBridge.exponentVector_tail,
    InterpolationMatrix.exponentVector_apply] using
      fullPeriodEntry_eq_fullJetCoeff r i.1 (InterpolationMatrix.exponentVector i.2.1) (a k)

noncomputable def upperWeightedRowMean {m : ℕ} (K : ℕ) (κ H : ℝ) (v w : Fin m → ℝ) : ℝ :=
  (∑ i : UpperRows K κ v H,
    transverseWeight w (InterpolationMatrix.exponentVector (fun u => i.2.1 u.succ))) /
      ((upperRowCount K κ v H : ℝ) * H)

noncomputable def upperMeanYCost {m K : ℕ} {κ H : ℝ} {v : Fin m → ℝ}
    (w₀ : ℝ) (a : UpperRows K κ v H → Fin (m + 1) →₀ ℕ) : ℝ :=
  w₀ * (∑ k, (a k 0 : ℝ)) / ((upperRowCount K κ v H : ℝ) * H)

noncomputable def upperNormalizedLog {m K : ℕ} {κ H : ℝ} {v : Fin m → ℝ}
    (r : Fin m → ℂ) (a : UpperRows K κ v H → Fin (m + 1) →₀ ℕ) : ℝ :=
  Real.log ‖(upperMinor r a).det‖ / ((upperRowCount K κ v H : ℝ) * H)

theorem upperMinor_le_cutoffCost {m K : ℕ} {κ H w₀ J A E xmin : ℝ}
    {v x w : Fin m → ℝ} (r : Fin m → ℂ) (R : NNReal)
    (a : UpperRows K κ v H → Fin (m + 1) →₀ ℕ)
    (hK : 0 < K) (hκ : 0 < κ) (hv : ∀ i, 0 < v i) (hH : 0 < H)
    (hw₀ : 0 < w₀) (hJ : 0 < J)
    (hR : 16 * (K : ℝ) < R) (hxmin : 0 < xmin) (hx : ∀ i, xmin ≤ x i)
    (hw : ∀ i, 0 < w i) (hE : Real.log 2 ≤ E)
    (hcol : ∀ k, w₀ * a k 0 + (∑ i, x i * (a k i.succ : ℝ)) ≤ J * H)
    (herr : ∀ j : Fin K, ∀ i, ‖(j.val : ℂ) * (r i - periodDirection)‖ ≤
      Real.exp (E - Real.log 2 - w i))
    (hne : (upperMinor r a).det ≠ 0) :
    upperNormalizedLog r a ≤
      -A + upperWeightedRowMean K κ H v w + ((R : ℝ) / w₀) * upperMeanYCost w₀ a +
      J * (E + Real.log (2 * R)) / xmin +
      upperCutoffCost K κ v x w J A (radiusCollisionCost R K) H := by
  let ι := UpperRows K κ v H
  let M := (upperRowCount K κ v H : ℝ)
  let c := radiusCollisionCost R K
  let C := (realWeightedSimplex (Fin.cons 1 (Fin.cons 1 w)) (A * H)).card
  let S := transverseIndices x (J * H)
  let U := (strictWeightedSimplex (Fin.cons κ (Fin.cons κ v)) H).card
  let B := ∑ i : ι, transverseWeight w (InterpolationMatrix.exponentVector (fun u => i.2.1 u.succ))
  let Y := ∑ k : ι, (a k 0 : ℝ)
  have hm0 := upperRows_pos hK hκ hv hH
  have hm : 0 < M := by unfold M; exact_mod_cast hm0
  have hc : 0 < c := radiusCollisionCost_pos hK hR
  have hMh : 0 < M * H := mul_pos hm hH
  have hcol' (k : ι) : (∑ i, x i * (a k i.succ : ℝ)) ≤ J * H :=
    (le_add_of_nonneg_left (mul_nonneg hw₀.le (Nat.cast_nonneg _))).trans (hcol k)
  have hb := sameMinor_finite_analytic r (fun i : ι => i.1.val) (fun i => i.2.1 0)
    (fun k => a k 0) (fun i => InterpolationMatrix.exponentVector (fun u => i.2.1 u.succ))
    (fun k i => a k i.succ) x w K R H (J * H) (A * H) E xmin hm0 hH hK hR
    (fun i => i.1.isLt) hxmin hx (mul_nonneg hJ.le hH.le) hcol' hE (fun i => herr i.1) hne
  have hD : (∑ g ∈ S, (max (A * H - transverseWeight w g) 0) ^ 2 / (4 * c)) ≤
      (C : ℝ) / (2 * c) := by
    rw [← Finset.sum_div]
    have hs := div_le_div_of_nonneg_right (sq_deficit_le_two_simplex x w (J * H) (A * H) hw)
      (by positivity : 0 ≤ 4 * c)
    refine hs.trans_eq ?_
    change 2 * (C : ℝ) / (4 * c) = (C : ℝ) / (2 * c)
    ring
  have hR1 : (1 : ℝ) ≤ R := by
    have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hlogR : 0 ≤ Real.log (2 * (R : ℝ)) := Real.log_nonneg (by linarith)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hQ : ((∑ k : ι, (∑ i : Fin m, a k i.succ : ℕ) : ℕ) : ℝ) * Real.log (2 * R) ≤
      M * (J * H / xmin) * Real.log (2 * R) := by
    apply mul_le_mul_of_nonneg_right _ hlogR
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _k : ι, J * H / xmin := Finset.sum_le_sum (fun k _ =>
        MatrixTranslationBounds.sum_exponents_le x (fun i => a k i.succ) _ _
          hxmin hx (hcol' k))
      _ = _ := by simp [M, upperRowCount, ι]
  have hL : (∑ i : ι, (i.2.1 0 : ℝ)) * Real.log 2 ≤
      (K : ℝ) * U * Real.log 2 := by
    apply mul_le_mul_of_nonneg_right _ hlog2
    have hs := upperRowOrder_sum_le (K := K) (H := H) hκ hv
    exact_mod_cast hs
  apply hb.trans
  change (- (A * H) * M + B +
      (∑ g ∈ S, (max (A * H - transverseWeight w g) 0) ^ 2 / (4 * c)) +
      (R : ℝ) * Y + (↑(∑ k : ι, (∑ i : Fin m, a k i.succ : ℕ) : ℕ) : ℝ) * Real.log (2 * R) +
      (∑ i : ι, (i.2.1 0 : ℝ)) * Real.log 2 + M * E * (J * H / xmin) +
      M * (Real.log M + c + Real.log 2)) / (M * H) + Real.log (S.card : ℝ) / H ≤ _
  have hnum := add_le_add (add_le_add hD hQ) hL
  calc
    _ ≤ (- (A * H) * M + B + (C : ℝ) / (2 * c) +
        (R : ℝ) * Y + M * (J * H / xmin) * Real.log (2 * R) +
        (K : ℝ) * U * Real.log 2 + M * E * (J * H / xmin) +
        M * (Real.log M + c + Real.log 2)) / (M * H) + Real.log (S.card : ℝ) / H := by
      refine add_le_add (div_le_div_of_nonneg_right ?_ hMh.le) le_rfl
      linarith only [hnum]
    _ = _ := by
      change _ = -A + B / (M * H) + ((R : ℝ) / w₀) * (w₀ * Y / (M * H)) +
        J * (E + Real.log (2 * R)) / xmin +
        ((C : ℝ) / (2 * c * (M * H)) + ((K : ℝ) * U * Real.log 2) / (M * H) +
          (Real.log M + c + Real.log 2 + Real.log (S.card : ℝ)) / H)
      field_simp
      ring

theorem upperMinor_eventually {m K : ℕ} {κ w₀ J A E xmin : ℝ}
    {v x w : Fin m → ℝ} (r : Fin m → ℂ) (R : NNReal)
    (hK : 0 < K) (hκ : 0 < κ) (hv : ∀ i, 0 < v i)
    (hw₀ : 0 < w₀) (hJ : 0 < J) (hA : 0 < A)
    (hR : 16 * (K : ℝ) < R) (hxmin : 0 < xmin) (hx : ∀ i, xmin ≤ x i)
    (hw : ∀ i, 0 < w i) (hE : Real.log 2 ≤ E)
    (herr : ∀ j : Fin K, ∀ i, ‖(j.val : ℂ) * (r i - periodDirection)‖ ≤
      Real.exp (E - Real.log 2 - w i))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop, ∀ a : UpperRows K κ v H → Fin (m + 1) →₀ ℕ,
      (∀ k, w₀ * a k 0 + (∑ i, x i * (a k i.succ : ℝ)) ≤ J * H) →
      (upperMinor r a).det ≠ 0 →
      upperNormalizedLog r a ≤
        -A + upperWeightedRowMean K κ H v w + ((R : ℝ) / w₀) * upperMeanYCost w₀ a +
        J * (E + Real.log (2 * R)) / xmin +
        upperQuadraticConstant K κ v w A (radiusCollisionCost R K) +
        Real.log 2 / (κ * (m + 2)) + ε := by
  have ht := tendsto_upperCutoffCost hK hκ hv (fun i => hxmin.trans_le (hx i)) hw hJ hA
    (radiusCollisionCost_pos hK hR)
  have he := ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
  filter_upwards [eventually_gt_atTop (0 : ℝ), he] with H hH hc
  intro a ha hn
  have hb := upperMinor_le_cutoffCost (A := A) r R a hK hκ hv hH hw₀ hJ hR hxmin hx hw hE ha herr hn
  have hcl : upperCutoffCost K κ v x w J A (radiusCollisionCost R K) H <
      upperQuadraticConstant K κ v w A (radiusCollisionCost R K) + Real.log 2 / (κ * (m + 2)) + ε := hc
  linarith only [hb, hcl]

end PiClose
