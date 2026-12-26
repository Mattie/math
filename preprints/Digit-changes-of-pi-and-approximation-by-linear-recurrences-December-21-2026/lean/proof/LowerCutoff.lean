import LowerArithmetic

namespace PiClose

open scoped BigOperators Topology
open OAI.PiExponent Filter

noncomputable section

theorem tendsto_lowerDeficitBound {m K : ℕ} {κ w B : ℝ} {v x : Fin m → ℝ}
    (hK : 0 < K) (hκ : 0 < κ) (hw : 0 < w) (hB : 0 < B)
    (hv : ∀ a, 0 < v a) (hx : ∀ a, 0 < x a) :
    Tendsto (lowerDeficitBound K κ v w x B) atTop
      (𝓝 ((K : ℝ) * B ^ (m + 2) / (lowerVolumeRatio K κ w v x * (m + 2)))) :=
  lower_tendsto_deficit_bound hK hκ hw hB hv hx

theorem sameMinor_eventually_arithmetic {m K : ℕ} {κ : ℝ} {v : Fin m → ℝ}
    (p : Fin m → ℤ) (q c n : Fin m → ℕ) (g : ℕ)
    (hq : ∀ a, 0 < q a) (hg : 1 ≤ g) (hqg : ∀ a, q a = c a * g ^ n a)
    (hK : 0 < K) (hκ : 0 < κ) (hv : ∀ a, 0 < v a)
    (x : Fin m → ℝ) (w U B ε : ℝ) (hw : 0 < w) (hx : ∀ a, 0 < x a)
    (hlog : ∀ a, Real.log (q a) ≤ x a) (hU0 : 0 ≤ U) (hU1 : U ≤ 1)
    (hshare : ∀ a, U * Real.log (q a) ≤ (n a : ℝ) * Real.log g)
    (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop,
      ∀ (l : UpperRows K κ v H → ℕ) (α : UpperRows K κ v H → Fin m → ℕ),
      (lowerFullMinor (MatrixArithmetic.rationalCenters p q) lowerRowCentre lowerRowOrder l
        lowerRowExponent α).det ≠ 0 →
      (∀ a, (∑ i : UpperRows K κ v H, lowerRowExponent i a) ≤ ∑ i, α i a) ∧
        -lowerMeanColumn w x l α + U * B + (1-U) * lowerMeanRow K κ v x H -
          lowerClearingCost α -
          U * ((K : ℝ) * B ^ (m + 2) / (lowerVolumeRatio K κ w v x * (m + 2))) - ε ≤
        Real.log ‖(lowerFullMinor (MatrixArithmetic.rationalCenters p q) lowerRowCentre
          lowerRowOrder l lowerRowExponent α).det‖ / lowerScale K κ v H := by
  have hlim := (tendsto_lowerDeficitBound hK hκ hw hB hv hx).const_mul U
  have hup := hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hup] with H hH hτ
  intro l α hdet
  obtain ⟨he, hh⟩ := sameMinor_finite_arithmetic p q c n g hq hg hqg
    hK hκ hv hH x w U B hw hx hlog hU0 hU1 hshare l α hdet
  exact ⟨he, by linarith only [hh, hτ]⟩

theorem sameMinor_ordinary_arithmetic {m K : ℕ} {κ H : ℝ} {v : Fin m → ℝ}
    (p : Fin m → ℤ) (q : Fin m → ℕ) (hq : ∀ a, 0 < q a)
    (hK : 0 < K) (hκ : 0 < κ) (hv : ∀ a, 0 < v a) (hH : 0 < H)
    (x : Fin m → ℝ) (w : ℝ) (hw : 0 < w) (hx : ∀ a, 0 < x a)
    (hlog : ∀ a, Real.log (q a) ≤ x a)
    (l : UpperRows K κ v H → ℕ) (α : UpperRows K κ v H → Fin m → ℕ)
    (hdet : (lowerFullMinor (MatrixArithmetic.rationalCenters p q) lowerRowCentre lowerRowOrder l
      lowerRowExponent α).det ≠ 0) :
    (∀ a, (∑ i : UpperRows K κ v H, lowerRowExponent i a) ≤ ∑ i, α i a) ∧
      -lowerMeanColumn w x l α + lowerMeanRow K κ v x H - lowerClearingCost α ≤
        Real.log ‖(lowerFullMinor (MatrixArithmetic.rationalCenters p q) lowerRowCentre
          lowerRowOrder l lowerRowExponent α).det‖ / lowerScale K κ v H := by
  simpa using sameMinor_finite_arithmetic p q q 0 1 hq le_rfl (fun a => by simp)
    hK hκ hv hH x w 0 0 hw hx hlog le_rfl zero_le_one (fun a => by simp) l α hdet

theorem lowerClearingCost_le_ordinary {m K : ℕ} {κ H C : ℝ} {v : Fin m → ℝ}
    (x : Fin m → ℝ) (w : ℝ) (hK : 0 < K) (hκ : 0 < κ) (hv : ∀ a, 0 < v a)
    (hH : 0 < H) (l : UpperRows K κ v H → ℕ) (α : UpperRows K κ v H → Fin m → ℕ)
    (hα : ∀ a, (∑ i : UpperRows K κ v H, lowerRowExponent i a) ≤ ∑ i, α i a)
    (hC : ∀ a, 6 * v a / κ ≤ C * x a) :
    lowerClearingCost α ≤ C * (lowerMeanColumn w x l α - lowerMeanLongitudinal w l -
      lowerMeanRow K κ v x H) := by
  have hh := lower_log_denom_le_six x v κ C hκ (fun a => (hv a).le) hC
    (fun i : UpperRows K κ v H => fun a => lowerRowExponent i a) α hα
  have hpos := lowerScale_pos hK hκ hv hH
  unfold lowerClearingCost lowerMeanColumn lowerMeanLongitudinal lowerMeanRow
  rw [Finset.sum_add_distrib, add_div, add_sub_cancel_left, ← sub_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hh hpos.le

end

end PiClose
