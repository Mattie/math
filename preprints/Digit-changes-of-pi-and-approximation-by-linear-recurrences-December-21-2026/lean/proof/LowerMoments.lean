import LowerCutoff

namespace PiClose

open scoped BigOperators Topology
open OAI.PiExponent Filter

noncomputable section

theorem lowerSimplexWeight_update {d : ℕ} (w : Fin d → ℝ) (a : Fin d → ℕ)
    (i : Fin d) (n : ℕ) :
    lowerSimplexWeight w (Function.update a i n) =
      lowerSimplexWeight w a + w i * ((n : ℝ) - a i) := by
  unfold lowerSimplexWeight
  have hh := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin d)))
    (fun j => w j * (Function.update a i n j : ℝ)) (Finset.mem_univ i)
  have ha := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin d)))
    (fun j => w j * (a j : ℝ)) (Finset.mem_univ i)
  simp only [Function.update_self] at hh
  have hs : (∑ j ∈ Finset.univ.erase i, w j * (Function.update a i n j : ℝ)) =
      ∑ j ∈ Finset.univ.erase i, w j * (a j : ℝ) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hs] at hh
  linarith only [hh, ha]

theorem lower_strict_simplex_coordinate_sum {d : ℕ} (w : Fin d → ℝ)
    (hw : ∀ i, 0 < w i) (H : ℝ) (i : Fin d) :
    (∑ a ∈ strictWeightedSimplex w H, a i) =
      (strictWeightedSimplex (Fin.cons (w i) w) (H - w i)).card := by
  classical
  let S := strictWeightedSimplex w H
  let Q (a : Fin d → ℕ) := Finset.range (a i)
  let F (p : Σ _ : Fin d → ℕ, ℕ) : Fin (d + 1) → ℕ :=
    Fin.cons p.2 (Function.update p.1 i (p.1 i - (p.2 + 1)))
  let G (b : Fin (d + 1) → ℕ) : Σ _ : Fin d → ℕ, ℕ :=
    ⟨Function.update (fun j => b j.succ) i (b i.succ + b 0 + 1), b 0⟩
  have hweight (a : Fin d → ℕ) (t : ℕ) (ht : t < a i) :
      lowerSimplexWeight (Fin.cons (w i) w) (F ⟨a,t⟩) = lowerSimplexWeight w a - w i := by
    unfold lowerSimplexWeight
    rw [Fin.sum_univ_succ]
    simp only [F, Fin.cons_zero, Fin.cons_succ]
    change w i * (t : ℝ) + lowerSimplexWeight w (Function.update a i (a i - (t + 1))) = _
    rw [lowerSimplexWeight_update, Nat.cast_sub (Nat.succ_le_of_lt ht)]
    push_cast
    unfold lowerSimplexWeight
    ring
  have hGF (p : Σ _ : Fin d → ℕ, ℕ) (hp : p ∈ S.sigma Q) : G (F p) = p := by
    have ht : p.2 < p.1 i := Finset.mem_range.mp (Finset.mem_sigma.mp hp).2
    apply Sigma.ext
    · funext j
      by_cases hj : j = i
      · subst j
        simp only [G, F, Fin.cons_zero, Fin.cons_succ, Function.update_self]
        omega
      · simp [G, F, Function.update_of_ne hj, show j.succ ≠ i.succ from fun h => hj (Fin.succ_injective _ h)]
    · exact heq_of_eq rfl
  have hFG (b : Fin (d + 1) → ℕ) : F (G b) = b := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      by_cases hj : j = i
      · subst j
        simp [F, G]
      · simp [F, G, Function.update_of_ne hj, show j.succ ≠ i.succ from fun h => hj (Fin.succ_injective _ h)]
  have hc : (S.sigma Q).card =
      (strictWeightedSimplex (Fin.cons (w i) w) (H - w i)).card := by
    refine Finset.card_bij (fun p _ => F p) ?_ ?_ ?_
    · intro p hp
      obtain ⟨ha, ht⟩ := Finset.mem_sigma.mp hp
      have ha' := (mem_strictWeightedSimplex hw).mp ha
      apply (mem_strictWeightedSimplex (upper_finCons_pos (hw i) hw)).mpr
      change lowerSimplexWeight (Fin.cons (w i) w) (F p) < H - w i
      rw [show F p = F ⟨p.1,p.2⟩ from rfl, hweight p.1 p.2 (Finset.mem_range.mp ht)]
      exact sub_lt_sub_right ha' _
    · intro p hp q hq he
      rw [← hGF p hp, ← hGF q hq, he]
    · intro b hb
      have ht : (G b).2 < (G b).1 i := by simp [G]
      have hh := (mem_strictWeightedSimplex (upper_finCons_pos (hw i) hw)).mp hb
      refine ⟨G b, Finset.mem_sigma.mpr ⟨?_, Finset.mem_range.mpr ht⟩, hFG b⟩
      apply (mem_strictWeightedSimplex hw).mpr
      change lowerSimplexWeight w (G b).1 < H
      have hs := hweight (G b).1 (G b).2 ht
      change lowerSimplexWeight (Fin.cons (w i) w) (F (G b)) = _ at hs
      rw [hFG b] at hs
      change lowerSimplexWeight (Fin.cons (w i) w) b < H - w i at hh
      linarith only [hh, hs]
  rw [Finset.card_sigma] at hc
  simpa [S, Q] using hc

theorem lower_tendsto_shifted_simplex {d : ℕ} (w : Fin d → ℝ) (hw : ∀ i, 0 < w i)
    (c : ℝ) :
    Tendsto (fun H : ℝ => ((strictWeightedSimplex w (H - c)).card : ℝ) / H ^ d)
      atTop (𝓝 (simplexDensity w)) := by
  have hshift : Tendsto (fun H : ℝ => H - c) atTop atTop :=
    tendsto_atTop_add_const_right _ (-c) tendsto_id
  have hfac : Tendsto (fun H : ℝ => ((H - c) / H) ^ d) atTop (𝓝 1) := by
    have h : Tendsto (fun H : ℝ => 1 - c / H) atTop (𝓝 1) := by
      have hinv := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul c
      simpa only [div_eq_mul_inv, mul_zero, sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    have h' := h.pow d
    simp only [one_pow] at h'
    apply h'.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
    congr 1
    field_simp [hH.ne']
  have h := ((tendsto_strictSimplex w hw).comp hshift).mul hfac
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop c, eventually_gt_atTop (0 : ℝ)] with H hc hH
  change (((strictWeightedSimplex w (H - c)).card : ℝ) / (H - c) ^ d) *
      ((H - c) / H) ^ d = ((strictWeightedSimplex w (H - c)).card : ℝ) / H ^ d
  rw [div_pow]
  field_simp [hH.ne', (sub_pos.mpr hc).ne']

theorem lower_tendsto_simplex_coordinate_moment {d : ℕ} (w : Fin d → ℝ)
    (hw : ∀ i, 0 < w i) (i : Fin d) :
    Tendsto (fun H : ℝ =>
      (∑ a ∈ strictWeightedSimplex w H, (a i : ℝ)) /
        (((strictWeightedSimplex w H).card : ℝ) * H)) atTop
      (𝓝 (1 / ((d + 1 : ℕ) * w i))) := by
  have h := (lower_tendsto_shifted_simplex (Fin.cons (w i) w)
    (upper_finCons_pos (hw i) hw) (w i)).div (tendsto_strictSimplex w hw)
      (simplexDensity_pos w hw).ne'
  have hv : simplexDensity (Fin.cons (w i) w) / simplexDensity w = 1 / ((d + 1 : ℕ) * w i) := by
    unfold simplexDensity
    rw [Fin.prod_univ_succ, Fin.cons_zero, Nat.factorial_succ]
    simp only [Fin.cons_succ, Nat.cast_mul]
    have hp : 0 < ∏ a, w a := Finset.prod_pos fun a _ => hw a
    have hfac : (0 : ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
    field_simp [hp.ne', (hw i).ne', hfac.ne']

  rw [hv] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
  rw [← Nat.cast_sum, lower_strict_simplex_coordinate_sum w hw H i]
  have hS : (0 : ℝ) < (strictWeightedSimplex w H).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, (mem_strictWeightedSimplex hw).2 (by simpa using hH)⟩
  change (((strictWeightedSimplex (Fin.cons (w i) w) (H - w i)).card : ℝ) / H ^ (d + 1)) /
    (((strictWeightedSimplex w H).card : ℝ) / H ^ d) = _
  rw [pow_succ]
  field_simp [hH.ne', hS.ne']




def lowerRowMoment {m : ℕ} (K : ℕ) (κ : ℝ) (v : Fin m → ℝ) (a : Fin (m + 1))
    (H : ℝ) : ℝ :=
  (∑ i : UpperRows K κ v H, (i.2.1 a : ℝ)) / lowerScale K κ v H

theorem lower_tendsto_row_moment {m K : ℕ} {κ : ℝ} {v : Fin m → ℝ}
    (hK : 0 < K) (hκ : 0 < κ) (hv : ∀ a, 0 < v a) (a : Fin (m + 1)) :
    Tendsto (lowerRowMoment K κ v a) atTop
      (𝓝 (1 / ((m + 2 : ℕ) * (Fin.cons κ v : Fin (m + 1) → ℝ) a))) := by
  apply (lower_tendsto_simplex_coordinate_moment (Fin.cons κ v)
    (upper_finCons_pos hκ hv) a).congr'
  filter_upwards with H
  unfold lowerRowMoment lowerScale
  rw [upperRowCount_eq, Nat.cast_mul, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_coe_sort (strictWeightedSimplex (Fin.cons κ v) H)
    (fun p => (p a : ℝ)), mul_assoc, mul_div_mul_left]
  exact_mod_cast hK.ne'

theorem lowerMeanRow_eq_sum_moments {m K : ℕ} {κ H : ℝ} {v : Fin m → ℝ}
    (x : Fin m → ℝ) :
    lowerMeanRow K κ v x H = ∑ a, x a * lowerRowMoment K κ v a.succ H := by
  unfold lowerMeanRow lowerRowMoment lowerWeight
  simp_rw [lowerRowExponent, InterpolationMatrix.exponentVector_apply]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.mul_sum, mul_div_assoc]

theorem lower_tendsto_mean_row {m K : ℕ} {κ : ℝ} {v : Fin m → ℝ}
    (hK : 0 < K) (hκ : 0 < κ) (hv : ∀ a, 0 < v a) (x : Fin m → ℝ) :
    Tendsto (lowerMeanRow K κ v x) atTop
      (𝓝 ((∑ a, x a / v a) / (m + 2 : ℝ))) := by
  have hh := tendsto_finsetSum (s := (Finset.univ : Finset (Fin m))) (fun a _ =>
    (lower_tendsto_row_moment hK hκ hv a.succ).const_mul (x a))
  have he : (∑ a, x a * (1 / ((m + 2 : ℕ) * (Fin.cons κ v : Fin (m + 1) → ℝ) a.succ))) =
      (∑ a, x a / v a) / (m + 2 : ℝ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Fin.cons_succ, Nat.cast_add, Nat.cast_ofNat]
    field_simp [(hv a).ne']
  rw [he] at hh
  exact hh.congr (fun H => (lowerMeanRow_eq_sum_moments (K := K) (κ := κ) (H := H) (v := v) x).symm)

end

end PiClose


