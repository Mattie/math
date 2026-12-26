import LowerCutoff
import UpperShared
import MeanWeight

namespace PiClose

open scoped BigOperators
open OAI.PiExponent

noncomputable section

variable {m K : ℕ} {κ H w : ℚ} {v x : Fin m → ℚ}

theorem lower_cast_weight (a : Fin (m + 1) →₀ ℕ) (w : ℚ) (x : Fin m → ℚ) :
    (jetWeight (Fin.cons w x) a : ℝ) =
      (w : ℝ) * (a 0 : ℝ) + lowerWeight (fun i => (x i : ℝ)) (fun i => a i.succ) := by
  simp only [jetWeight, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, lowerWeight]
  push_cast
  rfl

variable (r : Fin m → ℂ)

abbrev LowerBasis (K : ℕ) (r : Fin m → ℂ) (κ H w : ℚ) (v x : Fin m → ℚ) :=
  MeanCutoffBasis (meanFullJet (K := K) r) (Fin.cons κ v) (Fin.cons w x) H

def lowerBasisExp (hκ : 0 < κ) (hv : ∀ i, 0 < v i) (b : LowerBasis K r κ H w v x)
    (i : UpperRows K (κ : ℝ) (fun i => (v i : ℝ)) (H : ℝ)) : Fin (m + 1) →₀ ℕ :=
  upperMeanSelection hκ hv b i

theorem lowerBasisDet_eq (hκ : 0 < κ) (hv : ∀ i, 0 < v i) (b : LowerBasis K r κ H w v x)
    [Fintype (JetRows K (Fin.cons κ v) H)] [DecidableEq (JetRows K (Fin.cons κ v) H)] :
    (lowerFullMinor r lowerRowCentre lowerRowOrder
      (fun i => lowerBasisExp r hκ hv b i 0) lowerRowExponent
      (fun i a => lowerBasisExp r hκ hv b i a.succ)).det = b.matrix.det := by
  exact upperMinor_det_eq_mean hκ hv b

theorem lowerBasisCard_eq (hκ : 0 < κ) (hv : ∀ i, 0 < v i) (b : LowerBasis K r κ H w v x) :
    upperRowCount K (κ : ℝ) (fun i => (v i : ℝ)) (H : ℝ) = b.columns.card := by
  let e : UpperRows K (κ : ℝ) (fun i => (v i : ℝ)) (H : ℝ) ≃ ↥b.columns :=
    (upperMeanRowEquiv hκ hv).trans b.rowEquiv
  simpa only [upperRowCount, Fintype.card_coe] using Fintype.card_congr e

theorem lowerBasisSum_eq (hκ : 0 < κ) (hv : ∀ i, 0 < v i) (b : LowerBasis K r κ H w v x)
    {A : Type*} [AddCommMonoid A] (f : (Fin (m + 1) →₀ ℕ) → A) :
    (∑ i : UpperRows K (κ : ℝ) (fun i => (v i : ℝ)) (H : ℝ),
      f (lowerBasisExp r hκ hv b i)) = ∑ a ∈ b.columns, f a.exponent := by
  let e : UpperRows K (κ : ℝ) (fun i => (v i : ℝ)) (H : ℝ) ≃ ↥b.columns :=
    (upperMeanRowEquiv hκ hv).trans b.rowEquiv
  rw [← Finset.sum_coe_sort b.columns (fun a => f a.exponent)]
  exact Equiv.sum_comp e (fun a => f a.val.exponent)

theorem lowerBasisDegree_eq (hκ : 0 < κ) (hv : ∀ i, 0 < v i) (b : LowerBasis K r κ H w v x) :
    lowerMeanColumn (w : ℝ) (fun i => (x i : ℝ))
      (fun i => lowerBasisExp r hκ hv b i 0) (fun i a => lowerBasisExp r hκ hv b i a.succ) =
      meanDegree b := by
  unfold lowerMeanColumn meanDegree lowerScale
  simp_rw [← lower_cast_weight _ w x]
  rw [lowerBasisSum_eq r hκ hv b (fun a => (jetWeight (Fin.cons w x) a : ℝ)),
    lowerBasisCard_eq r hκ hv b, mul_comm (H : ℝ)]

theorem lowerBasisPower_eq (hκ : 0 < κ) (hv : ∀ i, 0 < v i) (b : LowerBasis K r κ H w v x) :
    lowerMeanLongitudinal (w : ℝ) (fun i => lowerBasisExp r hκ hv b i 0) = meanPower b 0 := by
  unfold lowerMeanLongitudinal meanPower lowerScale
  rw [← Finset.mul_sum, lowerBasisCard_eq r hκ hv b, mul_comm (H : ℝ)]
  simp only [Fin.cons_zero, Nat.cast_sum]
  rw [lowerBasisSum_eq r hκ hv b (fun a => (a 0 : ℝ))]

end

end PiClose




