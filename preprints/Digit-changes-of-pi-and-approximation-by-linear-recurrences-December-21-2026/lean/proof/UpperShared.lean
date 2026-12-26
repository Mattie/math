import UpperPaper
import LowerArithmetic
import MeanTail

open scoped BigOperators
open OAI.PiExponent

namespace PiClose

theorem upperMinor_eq_lowerFullMinor {m K : ℕ} {κ H : ℝ} {v : Fin m → ℝ}
    (r : Fin m → ℂ) (a : UpperRows K κ v H → Fin (m + 1) →₀ ℕ) :
    upperMinor r a =
      lowerFullMinor r (fun i => i.1.val) (fun i => i.2.1 0) (fun k => a k 0)
        (fun i => InterpolationMatrix.exponentVector (fun u => i.2.1 u.succ))
        (fun k u => a k u.succ) := rfl

theorem upperMinor_det_eq_lowerTruncated {m K : ℕ} {κ H : ℝ} {v : Fin m → ℝ}
    (p : Fin m → ℤ) (q : Fin m → ℕ) (hκ : 0 < κ) (hv : ∀ i, 0 < v i)
    (a : UpperRows K κ v H → Fin (m + 1) →₀ ℕ) :
    (upperMinor (fun i => approximatePeriod (p i) (q i)) a).det =
      (lowerMinor p q (lowerTruncation κ v) lowerRowCentre lowerRowOrder (fun k => a k 0)
        (fun i u => lowerRowExponent i u) (fun k u => a k u.succ)).det :=
  (lower_det_full_rows p q hκ hv (fun k => a k 0) (fun k u => a k u.succ)).symm

theorem upperWeightedRowMean_eq_lowerMeanRow {m K : ℕ} {κ H : ℝ}
    {v x : Fin m → ℝ} :
    upperWeightedRowMean K κ H v x = lowerMeanRow K κ v x H := rfl

theorem upperMeanYCost_eq_lowerMeanLongitudinal {m K : ℕ} {κ H w₀ : ℝ}
    {v : Fin m → ℝ} (a : UpperRows K κ v H → Fin (m + 1) →₀ ℕ) :
    upperMeanYCost w₀ a = lowerMeanLongitudinal w₀ (fun k => a k 0) := by
  unfold upperMeanYCost lowerMeanLongitudinal lowerScale
  rw [Finset.mul_sum]

theorem upper_castJetWeight {m : ℕ} (κ : ℚ) (v : Fin m → ℚ)
    (a : Fin (m + 1) →₀ ℕ) :
    (jetWeight (Fin.cons κ v) a : ℝ) =
      ∑ i, (Fin.cons (κ : ℝ) (fun u => (v u : ℝ)) : Fin (m + 1) → ℝ) i * (a i : ℝ) := by
  unfold jetWeight
  push_cast
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  rfl

/-- The mean-degree and analytic bounds use the same strict cutoff. -/
noncomputable def upperMeanRowEquiv {m K : ℕ} {κ H : ℚ} {v : Fin m → ℚ}
    (hκ : 0 < κ) (hv : ∀ i, 0 < v i) :
    UpperRows K (κ : ℝ) (fun i => (v i : ℝ)) (H : ℝ) ≃
      JetRows K (Fin.cons κ v) H where
  toFun i := ⟨i.1, ⟨InterpolationMatrix.exponentVector i.2.1, by
    have hi := (mem_strictWeightedSimplex (upper_finCons_pos
      (by exact_mod_cast hκ) (fun i => by exact_mod_cast hv i))).mp i.2.2
    have h : (jetWeight (Fin.cons κ v) (InterpolationMatrix.exponentVector i.2.1) : ℝ) < (H : ℝ) := by
      simpa only [upper_castJetWeight, InterpolationMatrix.exponentVector_apply] using hi
    exact_mod_cast h⟩⟩
  invFun i := ⟨i.1, ⟨fun u => i.2.1 u, by
    apply (mem_strictWeightedSimplex (upper_finCons_pos
      (by exact_mod_cast hκ) (fun i => by exact_mod_cast hv i))).mpr
    rw [← upper_castJetWeight]
    exact_mod_cast i.2.2⟩⟩
  left_inv i := Prod.ext rfl (Subtype.ext (funext
    (InterpolationMatrix.exponentVector_apply i.2.1)))
  right_inv i := Prod.ext rfl (Subtype.ext (FormalMatrixBridge.exponentVector_coe i.2.1))

noncomputable def upperMeanSelection {m K : ℕ} {κ H : ℚ} {v : Fin m → ℚ}
    {w : Fin (m + 1) → ℚ} {r : Fin m → ℂ}
    (hκ : 0 < κ) (hv : ∀ i, 0 < v i)
    (b : MeanCutoffBasis (meanFullJet (K := K) r) (Fin.cons κ v) w H) :
    UpperRows K (κ : ℝ) (fun i => (v i : ℝ)) (H : ℝ) → Fin (m + 1) →₀ ℕ :=
  fun i => (b.rowEquiv (upperMeanRowEquiv hκ hv i)).val.exponent

theorem upperMinor_eq_meanSubmatrix {m K : ℕ} {κ H : ℚ} {v : Fin m → ℚ}
    {w : Fin (m + 1) → ℚ} {r : Fin m → ℂ}
    (hκ : 0 < κ) (hv : ∀ i, 0 < v i)
    (b : MeanCutoffBasis (meanFullJet (K := K) r) (Fin.cons κ v) w H) :
    upperMinor r (upperMeanSelection hκ hv b) =
      b.matrix.submatrix (upperMeanRowEquiv hκ hv) (upperMeanRowEquiv hκ hv) := by
  ext i k
  rw [upperMinor_apply_fullJetCoeff]
  rfl

theorem upperMinor_det_eq_mean {m K : ℕ} {κ H : ℚ} {v : Fin m → ℚ}
    {w : Fin (m + 1) → ℚ} {r : Fin m → ℂ}
    [Fintype (JetRows K (Fin.cons κ v) H)] [DecidableEq (JetRows K (Fin.cons κ v) H)]
    (hκ : 0 < κ) (hv : ∀ i, 0 < v i)
    (b : MeanCutoffBasis (meanFullJet (K := K) r) (Fin.cons κ v) w H) :
    (upperMinor r (upperMeanSelection hκ hv b)).det = b.matrix.det := by
  rw [upperMinor_eq_meanSubmatrix, Matrix.det_submatrix_equiv_self]

theorem upperMeanYCost_eq_sum_columns {m K : ℕ} {κ H : ℚ} {v : Fin m → ℚ}
    {w : Fin (m + 1) → ℚ} {r : Fin m → ℂ}
    [Fintype (JetRows K (Fin.cons κ v) H)]
    (hκ : 0 < κ) (hv : ∀ i, 0 < v i) (w₀ : ℝ)
    (b : MeanCutoffBasis (meanFullJet (K := K) r) (Fin.cons κ v) w H) :
    upperMeanYCost w₀ (upperMeanSelection hκ hv b) =
      w₀ * (∑ a ∈ b.columns, (a.exponent 0 : ℝ)) / ((b.columns.card : ℝ) * (H : ℝ)) := by
  let e := (upperMeanRowEquiv hκ hv).trans b.rowEquiv
  have hc : upperRowCount K (κ : ℝ) (fun i => (v i : ℝ)) (H : ℝ) = b.columns.card := by
    unfold upperRowCount
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  unfold upperMeanYCost
  rw [hc]
  have hs := Equiv.sum_comp e (fun a : b.columns => (a.val.exponent 0 : ℝ))
  rw [Finset.sum_coe_sort b.columns (fun a => (a.exponent 0 : ℝ))] at hs
  rw [← hs]
  rfl

#print axioms paper_anupper
#print axioms paper_large_circle
#print axioms upperMinor_det_eq_mean
#print axioms upperMinor_det_eq_lowerTruncated

end PiClose


