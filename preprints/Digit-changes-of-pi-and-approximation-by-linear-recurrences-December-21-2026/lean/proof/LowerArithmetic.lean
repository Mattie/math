import LowerFullMinor
import LowerDeficit

namespace PiClose

open scoped BigOperators Topology
open OAI.PiExponent Filter

noncomputable section

variable {m K : ℕ} {κ H : ℝ} {v : Fin m → ℝ}

def lowerRowCentre (i : UpperRows K κ v H) : ℕ := i.1.val

def lowerRowOrder (i : UpperRows K κ v H) : ℕ := i.2.1 0

def lowerRowExponent (i : UpperRows K κ v H) : Fin m →₀ ℕ :=
  InterpolationMatrix.exponentVector (fun a => i.2.1 a.succ)

def lowerTruncation (κ : ℝ) (v : Fin m → ℝ) (a : Fin m) : ℕ := ⌈v a / κ⌉₊

theorem lower_row_inj :
    Function.Injective (fun i : UpperRows K κ v H =>
      (lowerRowCentre i, lowerRowOrder i, lowerRowExponent i)) := by
  intro i h hh
  apply Prod.ext (Fin.ext (congrArg Prod.fst hh))
  apply Subtype.ext
  funext a
  cases a using Fin.cases with
  | zero => exact congrArg (fun z => z.2.1) hh
  | succ a => simpa [lowerRowExponent] using congrArg (fun z => z.2.2 a) hh

theorem lower_row_weight (hκ : 0 < κ) (hv : ∀ a, 0 < v a) (i : UpperRows K κ v H) :
    κ * (lowerRowOrder i : ℝ) + (∑ a, v a * (lowerRowExponent i a : ℝ)) < H := by
  have h := (mem_strictWeightedSimplex (upper_finCons_pos hκ hv)).mp i.2.2
  rw [Fin.sum_univ_succ] at h
  simpa [lowerRowOrder, lowerRowExponent] using h

theorem lower_truncation_pos (hκ : 0 < κ) (hv : ∀ a, 0 < v a) (a : Fin m) :
    0 < lowerTruncation κ v a := by
  have h := Nat.le_ceil (v a / κ)
  have h' : (0 : ℝ) < lowerTruncation κ v a := (div_pos (hv a) hκ).trans_le h
  exact_mod_cast h'

theorem lower_det_full_rows (p : Fin m → ℤ) (q : Fin m → ℕ)
    (hκ : 0 < κ) (hv : ∀ a, 0 < v a)
    (l : UpperRows K κ v H → ℕ) (α : UpperRows K κ v H → Fin m → ℕ) :
    (lowerMinor p q (lowerTruncation κ v) lowerRowCentre lowerRowOrder l
      (fun i a => lowerRowExponent i a) α).det =
    (lowerFullMinor (MatrixArithmetic.rationalCenters p q) lowerRowCentre lowerRowOrder l
      lowerRowExponent α).det := by
  apply lower_det_truncation p q _ _ _ l _ α (lower_truncation_pos hκ hv) lower_row_inj
  intro i t γ ht
  have hT (a : Fin m) : v a ≤ κ * (lowerTruncation κ v a : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hκ).mp (Nat.le_ceil (v a / κ))
  have hh := (lowerShiftScalar_weight_le (lowerTruncation κ v) κ v hκ hT _ _ _ _ ht).trans_lt
    (lower_row_weight hκ hv i)
  have hmem : Fin.cons t (fun a => γ a) ∈ strictWeightedSimplex (Fin.cons κ v) H := by
    apply (mem_strictWeightedSimplex (upper_finCons_pos hκ hv)).mpr
    simpa [Fin.sum_univ_succ] using hh
  refine ⟨(i.1, ⟨_, hmem⟩), rfl, rfl, ?_⟩
  ext a
  simp [lowerRowExponent]

def lowerScale (K : ℕ) (κ : ℝ) (v : Fin m → ℝ) (H : ℝ) : ℝ :=
  (upperRowCount K κ v H : ℝ) * H

def lowerMeanColumn (w : ℝ) (x : Fin m → ℝ) (l : UpperRows K κ v H → ℕ)
    (α : UpperRows K κ v H → Fin m → ℕ) : ℝ :=
  (∑ i, (w * (l i : ℝ) + lowerWeight x (α i))) / lowerScale K κ v H

def lowerMeanLongitudinal (w : ℝ) (l : UpperRows K κ v H → ℕ) : ℝ :=
  (∑ i, w * (l i : ℝ)) / lowerScale K κ v H

def lowerMeanRow (K : ℕ) (κ : ℝ) (v x : Fin m → ℝ) (H : ℝ) : ℝ :=
  (∑ i : UpperRows K κ v H, lowerWeight x (fun a => lowerRowExponent i a)) /
    lowerScale K κ v H

def lowerClearingCost (α : UpperRows K κ v H → Fin m → ℕ) : ℝ :=
  Real.log (lowerDenom (lowerLCM (lowerTruncation κ v))
    (lowerExponents (fun i a => lowerRowExponent i a) α)) / lowerScale K κ v H

def lowerDeficitBound (K : ℕ) (κ : ℝ) (v : Fin m → ℝ) (w : ℝ) (x : Fin m → ℝ)
    (B H : ℝ) : ℝ :=
  (K : ℝ) * ((realWeightedSimplex (Fin.cons 1 (Fin.cons w x)) (B * H)).card : ℝ) /
    lowerScale K κ v H

theorem lowerScale_pos (hK : 0 < K) (hκ : 0 < κ) (hv : ∀ a, 0 < v a)
    (hH : 0 < H) : 0 < lowerScale K κ v H :=
  mul_pos (by exact_mod_cast upperRows_pos hK hκ hv hH) hH

/-- Finite form of eq:arlower on the full logarithmic minor, with the cutoff error
represented by a weighted simplex of one extra dimension. -/
theorem sameMinor_finite_arithmetic (p : Fin m → ℤ) (q c n : Fin m → ℕ)
    (g : ℕ) (hq : ∀ a, 0 < q a) (hg : 1 ≤ g) (hqg : ∀ a, q a = c a * g ^ n a)
    (hK : 0 < K) (hκ : 0 < κ) (hv : ∀ a, 0 < v a) (hH : 0 < H)
    (x : Fin m → ℝ) (w U B : ℝ) (hw : 0 < w) (hx : ∀ a, 0 < x a)
    (hlog : ∀ a, Real.log (q a) ≤ x a) (hU0 : 0 ≤ U) (hU1 : U ≤ 1)
    (hshare : ∀ a, U * Real.log (q a) ≤ (n a : ℝ) * Real.log g)
    (l : UpperRows K κ v H → ℕ) (α : UpperRows K κ v H → Fin m → ℕ)
    (hdet : (lowerFullMinor (MatrixArithmetic.rationalCenters p q) lowerRowCentre lowerRowOrder l
      lowerRowExponent α).det ≠ 0) :
    (∀ a, (∑ i : UpperRows K κ v H, lowerRowExponent i a) ≤ ∑ i, α i a) ∧
    -lowerMeanColumn w x l α + U * B + (1-U) * lowerMeanRow K κ v x H - lowerClearingCost α -
      U * lowerDeficitBound K κ v w x B H ≤
        Real.log ‖(lowerFullMinor (MatrixArithmetic.rationalCenters p q) lowerRowCentre
          lowerRowOrder l lowerRowExponent α).det‖ / lowerScale K κ v H := by
  classical
  have hbridge := lower_det_full_rows p q hκ hv l α
  let T := lowerTruncation κ v
  let d (a : Fin m) := ∑ i, α i a
  have hd (i : UpperRows K κ v H) (a : Fin m) : α i a ≤ d a :=
    Finset.single_le_sum (f := fun h => α h a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hh := lower_finite_arithmetic p q T c n d g K hq hg hqg x w U (B * H) hw hx hlog hU0 hU1
    hshare lowerRowCentre lowerRowOrder l (fun i a => lowerRowExponent i a) α
    (fun i => i.1.isLt) hd (hbridge.trans_ne hdet)
  rw [hbridge] at hh
  refine ⟨hh.1, ?_⟩
  have hnorm := lowerScale_pos hK hκ hv hH
  have hdef := mul_le_mul_of_nonneg_left (lower_label_deficit_le_count K w x hw hx (B * H)) hU0
  have hscale_eq : (Fintype.card (UpperRows K κ v H) : ℝ) * H = lowerScale K κ v H := rfl
  have hbound :
      -(∑ i, (w * l i + lowerWeight x (α i))) +
        (1-U) * (∑ i : UpperRows K κ v H, lowerWeight x (fun a => lowerRowExponent i a)) +
        U * (B * lowerScale K κ v H -
          (K : ℝ) * ((realWeightedSimplex (Fin.cons 1 (Fin.cons w x)) (B * H)).card : ℝ)) -
        Real.log (lowerDenom (lowerLCM T) (lowerExponents (fun i a => lowerRowExponent i a) α)) ≤
      Real.log ‖(lowerFullMinor (MatrixArithmetic.rationalCenters p q) lowerRowCentre lowerRowOrder l
        lowerRowExponent α).det‖ := by
    rw [← hscale_eq]
    linarith only [hh.2, hdef]
  apply (le_div_iff₀ hnorm).mpr
  unfold lowerMeanColumn lowerMeanRow lowerClearingCost lowerDeficitBound
  simp only [add_mul, sub_mul, neg_mul, mul_assoc, div_mul_cancel₀ _ hnorm.ne']
  dsimp only [T] at hbound
  linarith only [hbound]
theorem lowerClearingCost_le {C : ℝ} (x : Fin m → ℝ) (w : ℝ)
    (hK : 0 < K) (hκ : 0 < κ) (hv : ∀ a, 0 < v a) (hH : 0 < H)
    (l : UpperRows K κ v H → ℕ) (α : UpperRows K κ v H → Fin m → ℕ)
    (hα : ∀ a, (∑ i : UpperRows K κ v H, lowerRowExponent i a) ≤ ∑ i, α i a)
    (hT : ∀ a, Real.log (lowerLCM (lowerTruncation κ v) a) ≤ C * x a) :
    lowerClearingCost α ≤ C * (lowerMeanColumn w x l α - lowerMeanLongitudinal w l -
      lowerMeanRow K κ v x H) := by
  have hh := lower_log_denom_le x (lowerTruncation κ v) C
    (fun i : UpperRows K κ v H => fun a => lowerRowExponent i a) α hα hT
  have hpos := lowerScale_pos hK hκ hv hH
  unfold lowerClearingCost lowerMeanColumn lowerMeanLongitudinal lowerMeanRow
  rw [Finset.sum_add_distrib, add_div, add_sub_cancel_left, ← sub_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hh hpos.le

end

end PiClose

