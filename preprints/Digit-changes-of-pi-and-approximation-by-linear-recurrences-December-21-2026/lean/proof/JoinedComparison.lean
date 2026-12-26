import JoinedRows

open scoped BigOperators Topology
open Filter OAI.PiExponent

namespace PiClose

noncomputable def joinedColumnMean {m K : ℕ} {κ H : ℝ} {v : Fin m → ℝ}
    (w₀ : ℝ) (x : Fin m → ℝ) (a : UpperRows K κ v H → Fin (m + 1) →₀ ℕ) : ℝ :=
  lowerMeanColumn w₀ x (fun k => a k 0) (fun k i => a k i.succ)

/-- One minor supplies the simultaneous degree and longitudinal cost bounds. -/
def JoinedCofinalMinors {m : ℕ} (K : ℕ) (κ w₀ : ℝ) (v x : Fin m → ℝ)
    (r : Fin m → ℂ) (J G₀ P₀ : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ T : ℝ, ∃ H : ℝ, T ≤ H ∧
    ∃ a : UpperRows K κ v H → Fin (m + 1) →₀ ℕ,
      (upperMinor r a).det ≠ 0 ∧
      (∀ k, w₀ * (a k 0 : ℝ) + ∑ i, x i * (a k i.succ : ℝ) ≤ J * H) ∧
      joinedColumnMean w₀ x a ≤ G₀ + η ∧ upperMeanYCost w₀ a ≤ P₀ + η

private theorem joined_cancel {m K : ℕ} {κ w₀ J G₀ P₀ A C D shareWeight L E t : ℝ}
    {v x y : Fin m → ℝ} {r : Fin m → ℂ}
    (hK : 0 < K) (hκ : 0 < κ) (hv : ∀ i, 0 < v i)
    (hweight : 0 ≤ shareWeight) (hL : 0 ≤ L) (ht : 0 ≤ t)
    (hminors : JoinedCofinalMinors K κ w₀ v x r J G₀ P₀)
    (hupper : ∀ η : ℝ, 0 < η → ∀ᶠ H : ℝ in atTop,
      ∀ a : UpperRows K κ v H → Fin (m + 1) →₀ ℕ,
        (∀ k, w₀ * (a k 0 : ℝ) + ∑ i, x i * (a k i.succ : ℝ) ≤ J * H) →
        (upperMinor r a).det ≠ 0 →
        upperNormalizedLog r a ≤
          -A + upperWeightedRowMean K κ H v y + t * upperMeanYCost w₀ a + E + η)
    (hlower : ∀ η : ℝ, 0 < η → ∀ᶠ H : ℝ in atTop,
      ∀ a : UpperRows K κ v H → Fin (m + 1) →₀ ℕ,
        (upperMinor r a).det ≠ 0 →
        -joinedColumnMean w₀ x a + C + shareWeight * upperWeightedRowMean K κ H v x -
          L * (joinedColumnMean w₀ x a - upperWeightedRowMean K κ H v x) - D - η ≤
            upperNormalizedLog r a) :
    A + C ≤ G₀ + joinedRowLimit v y - shareWeight * joinedRowLimit v x +
      L * (G₀ - joinedRowLimit v x) + D + E + t * P₀ := by
  by_contra! hn
  let F := G₀ + joinedRowLimit v y - shareWeight * joinedRowLimit v x +
    L * (G₀ - joinedRowLimit v x) + D + E + t * P₀
  let S := 4 + 2 * L + shareWeight + t
  have hS : 0 < S := by dsimp [S]; positivity
  let η := (A + C - F) / (2 * S)
  have hη : 0 < η := div_pos (sub_pos.mpr hn) (by positivity)
  have hx := (joined_tendsto_rowMean hK hκ hv x).eventually
    (lt_mem_nhds (sub_lt_self _ hη))
  have hy := (joined_tendsto_rowMean hK hκ hv y).eventually
    (gt_mem_nhds (lt_add_of_pos_right _ hη))
  have he := ((hupper η hη).and (hlower η hη)).and (hx.and hy)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 he
  obtain ⟨H, hH, a, hne, hcol, hG, hP⟩ := hminors η hη T
  obtain ⟨⟨hu, hl⟩, hw, hν⟩ := hT H hH
  have h₁ := hu a hcol hne
  have h₂ := hl a hne
  have h₃ := mul_le_mul_of_nonneg_left hG (show 0 ≤ 1 + L by positivity)
  have h₄ := mul_le_mul_of_nonneg_left hw.le (add_nonneg hweight hL)
  have h₅ := mul_le_mul_of_nonneg_left hP ht
  have hmain : A + C ≤ F + S * η := by
    unfold F S
    linarith only [h₁, h₂, h₃, h₄, h₅, hν]
  have heq : S * η = (A + C - F) / 2 := by
    unfold η
    field_simp
  rw [heq] at hmain
  change F < A + C at hn
  linarith only [hmain, hn]

/-- The analytic costs shared by the ordinary and common-base comparisons. -/
noncomputable def joinedAnalyticCost {m : ℕ} (K : ℕ) (κ w₀ : ℝ)
    (v x ν : Fin m → ℝ) (R J A xmin νmax : ℝ) : ℝ :=
  J * (Real.log (8 * (K : ℝ) * R) + νmax) / xmin +
  w₀ * A ^ (m + 2) / (2 * radiusCollisionCost R K *
    upperVolumeRatio K κ w₀ x v * (m + 2) * ∏ i, ν i) +
  Real.log 2 / (κ * (m + 2))

theorem joined_same_base {m K : ℕ} {κ w₀ J A B xmin νmax U L G₀ P₀ : ℝ}
    (p : Fin m → ℤ) (q f n : Fin m → ℕ) (g : ℕ) (ν v : Fin m → ℝ) (R : NNReal)
    (hK : 0 < K) (hκ : 0 < κ) (hv : ∀ i, 0 < v i)
    (hw₀ : 0 < w₀) (hJ : 0 < J) (hA : 0 < A) (hB : 0 < B)
    (hR : 16 * (K : ℝ) < R) (hxmin : 0 < xmin)
    (hx : ∀ i, xmin ≤ upperRoundedWeights q i)
    (hq : ∀ i, 1 ≤ q i) (hν : ∀ i, 0 < ν i) (hνmax0 : 0 ≤ νmax)
    (hνmax : ∀ i, ν i ≤ νmax)
    (happrox : ∀ i, |Real.pi - (p i : ℝ) / q i| ≤ (q i : ℝ) ^ (-ν i))
    (hg : 1 ≤ g) (hqg : ∀ i, q i = f i * g ^ n i)
    (hU0 : 0 ≤ U) (hU1 : U ≤ 1)
    (hshare : ∀ i, U * Real.log (q i) ≤ (n i : ℝ) * Real.log g)
    (hL : 0 ≤ L)
    (hclear : ∀ i, Real.log (lowerLCM (lowerTruncation κ v) i) ≤ L * upperRoundedWeights q i)
    (hminors : JoinedCofinalMinors K κ w₀ v (upperRoundedWeights q)
      (fun i => approximatePeriod (p i) (q i)) J G₀ P₀) :
    let x := upperRoundedWeights q
    let W₀ := joinedRowLimit v x
    let N₀ := joinedRowLimit v (fun i => ν i * x i)
    A + U * B ≤ G₀ + N₀ - (1-U) * W₀ + L * (G₀-W₀) +
      U * ((K : ℝ) * B ^ (m + 2) / (upperVolumeRatio K κ w₀ x v * (m + 2))) +
      joinedAnalyticCost K κ w₀ v x ν R J A xmin νmax + ((R : ℝ) / w₀) * P₀ := by
  let x := upperRoundedWeights q
  let r := fun i => approximatePeriod (p i) (q i)
  have hx' (i : Fin m) : 0 < x i := hxmin.trans_le (hx i)
  have hp : ∀ i, 0 < q i := hq
  have hlog (i : Fin m) : Real.log (q i) ≤ x i := Nat.le_ceil _
  have hrad : 0 ≤ (R : ℝ) / w₀ := div_nonneg R.2 hw₀.le
  have hu := fun η hη => paper_analytic_radius (w₀ := w₀) (J := J) (A := A)
    p q ν v R hK hκ hv hw₀ hJ hA hR hxmin hx hq hν hνmax0 hνmax happrox (ε := η) hη
  apply joined_cancel hK hκ hv (sub_nonneg.mpr hU1) hL hrad hminors
  · intro η hη
    filter_upwards [hu η hη] with H hH
    intro a hcol hn
    have hh := hH a hcol hn
    unfold joinedAnalyticCost
    linarith only [hh]
  · intro η hη
    have he := sameMinor_eventually_arithmetic p q f n g hp hg hqg hK hκ hv
      x w₀ U B η hw₀ hx' hlog hU0 hU1 hshare hB hη
    filter_upwards [he, eventually_gt_atTop (0 : ℝ)] with H hH hpH
    intro a hne
    rw [upperMinor_eq_lowerFullMinor] at hne
    obtain ⟨hα, hl⟩ := hH (fun k => a k 0) (fun k i => a k i.succ) hne
    have hc := lowerClearingCost_le x w₀ hK hκ hv hpH (fun k => a k 0) (fun k i => a k i.succ) hα hclear
    rw [← upperMeanYCost_eq_lowerMeanLongitudinal a, ← upperWeightedRowMean_eq_lowerMeanRow] at hc
    have hy : 0 ≤ upperMeanYCost w₀ a := by
      unfold upperMeanYCost
      positivity
    have hy' := mul_nonneg hL hy
    change -joinedColumnMean w₀ x a + U * B + (1-U) * upperWeightedRowMean K κ H v x -
      lowerClearingCost (fun k i => a k i.succ) -
      U * ((K : ℝ) * B ^ (m + 2) / (upperVolumeRatio K κ w₀ x v * (m + 2))) -
      η ≤ upperNormalizedLog r a at hl
    change lowerClearingCost (fun k i => a k i.succ) ≤
      L * (joinedColumnMean w₀ x a - upperMeanYCost w₀ a -
        upperWeightedRowMean K κ H v x) at hc
    linarith only [hl, hc, hy']

theorem joined_ordinary {m K : ℕ} {κ w₀ J A xmin νmax L G₀ P₀ : ℝ}
    (p : Fin m → ℤ) (q : Fin m → ℕ) (ν v : Fin m → ℝ) (R : NNReal)
    (hK : 0 < K) (hκ : 0 < κ) (hv : ∀ i, 0 < v i)
    (hw₀ : 0 < w₀) (hJ : 0 < J) (hA : 0 < A)
    (hR : 16 * (K : ℝ) < R) (hxmin : 0 < xmin)
    (hx : ∀ i, xmin ≤ upperRoundedWeights q i)
    (hq : ∀ i, 1 ≤ q i) (hν : ∀ i, 0 < ν i) (hνmax0 : 0 ≤ νmax)
    (hνmax : ∀ i, ν i ≤ νmax)
    (happrox : ∀ i, |Real.pi - (p i : ℝ) / q i| ≤ (q i : ℝ) ^ (-ν i))
    (hL : 0 ≤ L) (hclear : ∀ i, 6 * v i / κ ≤ L * upperRoundedWeights q i)
    (hminors : JoinedCofinalMinors K κ w₀ v (upperRoundedWeights q)
      (fun i => approximatePeriod (p i) (q i)) J G₀ P₀) :
    let x := upperRoundedWeights q
    let W₀ := joinedRowLimit v x
    let N₀ := joinedRowLimit v (fun i => ν i * x i)
    A ≤ G₀ + N₀ - W₀ + L * (G₀-W₀) +
      joinedAnalyticCost K κ w₀ v x ν R J A xmin νmax + ((R : ℝ) / w₀) * P₀ := by
  let x := upperRoundedWeights q
  let r := fun i => approximatePeriod (p i) (q i)
  have hx' (i : Fin m) : 0 < x i := hxmin.trans_le (hx i)
  have hp : ∀ i, 0 < q i := hq
  have hlog (i : Fin m) : Real.log (q i) ≤ x i := Nat.le_ceil _
  have hrad : 0 ≤ (R : ℝ) / w₀ := div_nonneg R.2 hw₀.le
  have hu := fun η hη => paper_analytic_radius (w₀ := w₀) (J := J) (A := A)
    p q ν v R hK hκ hv hw₀ hJ hA hR hxmin hx hq hν hνmax0 hνmax happrox (ε := η) hη
  suffices h : A + 0 ≤ G₀ + joinedRowLimit v (fun i => ν i * x i) -
      1 * joinedRowLimit v x + L * (G₀ - joinedRowLimit v x) +
      0 + joinedAnalyticCost K κ w₀ v x ν R J A xmin νmax + ((R : ℝ) / w₀) * P₀ by
    simpa only [add_zero, one_mul] using h
  apply joined_cancel hK hκ hv zero_le_one hL hrad hminors
  · intro η hη
    filter_upwards [hu η hη] with H hH
    intro a hcol hn
    have hh := hH a hcol hn
    unfold joinedAnalyticCost
    linarith only [hh]
  · intro η hη
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hpH
    intro a hne
    rw [upperMinor_eq_lowerFullMinor] at hne
    obtain ⟨hα, hl⟩ := sameMinor_ordinary_arithmetic p q hp hK hκ hv hpH x w₀
      hw₀ hx' hlog (fun k => a k 0) (fun k i => a k i.succ) hne
    have hc := lowerClearingCost_le_ordinary x w₀ hK hκ hv hpH (fun k => a k 0) (fun k i => a k i.succ) hα hclear
    rw [← upperMeanYCost_eq_lowerMeanLongitudinal a, ← upperWeightedRowMean_eq_lowerMeanRow] at hc
    have hy : 0 ≤ upperMeanYCost w₀ a := by
      unfold upperMeanYCost
      positivity
    have hy' := mul_nonneg hL hy
    change -joinedColumnMean w₀ x a + upperWeightedRowMean K κ H v x -
      lowerClearingCost (fun k i => a k i.succ) ≤ upperNormalizedLog r a at hl
    change lowerClearingCost (fun k i => a k i.succ) ≤
      L * (joinedColumnMean w₀ x a - upperMeanYCost w₀ a -
        upperWeightedRowMean K κ H v x) at hc
    linarith only [hl, hc, hy', hη]

#print axioms joined_same_base
#print axioms joined_ordinary

end PiClose


