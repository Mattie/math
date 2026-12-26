import UpperShared
import LowerCutoff

open scoped BigOperators Topology
open Filter OAI.PiExponent

namespace PiClose

private def joinedCoordinateAdjustment {d : ℕ} (i : Fin d) (t : ℕ) (a : Fin d → ℕ) :
    Fin d → ℕ :=
  Function.update a i (a i - t)

private theorem joined_adjust_sum {d : ℕ} (u : Fin d → ℝ) (i : Fin d)
    (a : Fin d → ℕ) {t : ℕ} (ht : t ≤ a i) :
    (∑ j, u j * (joinedCoordinateAdjustment i t a j : ℝ)) =
      (∑ j, u j * (a j : ℝ)) - u i * (t : ℝ) := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add Finset.univ (fun j => u j * (a j : ℝ)) (Finset.mem_univ i)]
  have h : (∑ j ∈ Finset.univ.erase i, u j * (joinedCoordinateAdjustment i t a j : ℝ)) =
      ∑ j ∈ Finset.univ.erase i, u j * (a j : ℝ) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [joinedCoordinateAdjustment, Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [h]
  simp [joinedCoordinateAdjustment, Nat.cast_sub ht, mul_sub]

theorem joined_coordinateMoment_count {d : ℕ} (u : Fin d → ℝ)
    (hu : ∀ j, 0 < u j) (i : Fin d) (H : ℝ) :
    (∑ a ∈ strictWeightedSimplex u H, a i) =
      (strictWeightedSimplex (Fin.cons (u i) u) (H - u i)).card := by
  classical
  let S := strictWeightedSimplex u H
  let T := strictWeightedSimplex (Fin.cons (u i) u) (H - u i)
  let Q := fun a : Fin d → ℕ => Finset.range (a i)
  let F : (Σ _ : Fin d → ℕ, ℕ) → Fin (d + 1) → ℕ :=
    fun p => Fin.cons p.2 (joinedCoordinateAdjustment i (p.2 + 1) p.1)
  have hT (a : Fin d → ℕ) {k : ℕ} (hk : k < a i) :
      (∑ j, (Fin.cons (u i) u : Fin (d + 1) → ℝ) j * (F ⟨a, k⟩ j : ℝ)) =
        (∑ j, u j * (a j : ℝ)) - u i := by
    rw [Fin.sum_univ_succ]
    simp only [F, Fin.cons_zero, Fin.cons_succ]
    rw [joined_adjust_sum u i a hk, Nat.cast_succ]
    ring
  have hcard : (S.sigma Q).card = T.card := by
    apply Finset.card_bij (fun p _ => F p)
    · intro p hp
      obtain ⟨ha, hk⟩ := Finset.mem_sigma.mp hp
      apply (mem_strictWeightedSimplex (upper_finCons_pos (hu i) hu)).2
      rw [hT p.1 (Finset.mem_range.mp hk)]
      exact sub_lt_sub_right ((mem_strictWeightedSimplex hu).1 ha) _
    · intro p hp q hq he
      have hk : p.2 = q.2 := congrFun he 0
      have ha : p.1 = q.1 := by
        funext j
        have hj := congrFun he j.succ
        change joinedCoordinateAdjustment i (p.2 + 1) p.1 j =
          joinedCoordinateAdjustment i (q.2 + 1) q.1 j at hj
        by_cases hji : j = i
        · subst j
          simp only [joinedCoordinateAdjustment, Function.update_self] at hj
          have hp' := Finset.mem_range.mp (Finset.mem_sigma.mp hp).2
          have hq' := Finset.mem_range.mp (Finset.mem_sigma.mp hq).2
          change p.2 < p.1 i at hp'
          change q.2 < q.1 i at hq'
          omega
        · simpa [joinedCoordinateAdjustment, Function.update_of_ne hji] using hj
      exact Sigma.ext ha (heq_of_eq hk)
    · intro b hb
      let k := b 0
      let a : Fin d → ℕ := Function.update (fun j => b j.succ) i (b i.succ + (k + 1))
      have hk : k < a i := by simp [a]; omega
      have hF : F ⟨a,k⟩ = b := by
        funext j
        cases j using Fin.cases with
        | zero => rfl
        | succ j =>
          by_cases hji : j = i
          · subst j
            simp [F, joinedCoordinateAdjustment, a]
          · change joinedCoordinateAdjustment i (k + 1) a j = b j.succ
            simp only [joinedCoordinateAdjustment, a, Function.update_of_ne hji]
      refine ⟨⟨a,k⟩, Finset.mem_sigma.mpr ⟨?_, Finset.mem_range.mpr hk⟩, hF⟩
      have hh := (mem_strictWeightedSimplex (upper_finCons_pos (hu i) hu)).1 hb
      rw [← hF, hT a hk] at hh
      exact (mem_strictWeightedSimplex hu).2 (by linarith)
  simpa only [Finset.card_sigma, Q, Finset.card_range] using hcard

theorem joined_tendsto_coordinateMoment {d : ℕ} (u : Fin d → ℝ)
    (hu : ∀ i, 0 < u i) (i : Fin d) :
    Tendsto (fun H : ℝ => ((∑ a ∈ strictWeightedSimplex u H, a i : ℕ) : ℝ) /
        H ^ (d + 1)) atTop (𝓝 (simplexDensity (Fin.cons (u i) u))) := by
  have hshift : Tendsto (fun H : ℝ => H - u i) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right _ _ (tendsto_id (α := ℝ))
  have hq : Tendsto (fun H : ℝ => ((H - u i) / H) ^ (d + 1)) atTop (𝓝 1) := by
    have hi := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (u i)
    have hp := (tendsto_const_nhds (x := (1 : ℝ))).sub hi
    have hr : Tendsto (fun H : ℝ => (H - u i) / H) atTop (𝓝 1) := by
      apply (show Tendsto (fun H : ℝ => 1 - u i * H⁻¹) atTop (𝓝 1) by simpa using hp).congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
      field_simp
    simpa using hr.pow (d + 1)
  have hb := ((tendsto_strictSimplex _ (upper_finCons_pos (hu i) hu)).comp hshift).mul hq
  rw [mul_one] at hb
  apply hb.congr'
  filter_upwards [eventually_gt_atTop (u i)] with H hH
  simp only [Function.comp_apply, joined_coordinateMoment_count u hu i, div_pow]
  have hH0 : 0 < H := (hu i).trans hH
  have hh : 0 < H - u i := sub_pos.mpr hH
  field_simp

noncomputable def joinedRowLimit {m : ℕ} (v w : Fin m → ℝ) : ℝ :=
  (∑ i, w i / v i) / (m + 2)

theorem joined_tendsto_rowMean {m K : ℕ} {κ : ℝ} {v : Fin m → ℝ}
    (hK : 0 < K) (hκ : 0 < κ) (hv : ∀ i, 0 < v i) (w : Fin m → ℝ) :
    Tendsto (fun H : ℝ => upperWeightedRowMean K κ H v w) atTop (𝓝 (joinedRowLimit v w)) := by
  let u : Fin (m + 1) → ℝ := Fin.cons κ v
  have hu := upper_finCons_pos hκ hv
  let M := fun H => (upperRowCount K κ v H : ℝ)
  have hM : Tendsto (fun H : ℝ => M H * H / H ^ (m + 2)) atTop
      (𝓝 ((K : ℝ) * simplexDensity u)) := by
    apply (tendsto_upperRowCount (K := K) hκ hv).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
    change M H / H ^ (m+1) = _
    rw [show m+2 = (m+1)+1 by omega, pow_succ _ (m+1)]
    field_simp
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hden : 0 < (K : ℝ) * simplexDensity u :=
    mul_pos hK' (simplexDensity_pos u hu)
  have hlim (i : Fin m) : Tendsto (fun H : ℝ =>
      w i * ((K : ℝ) * ((∑ a ∈ strictWeightedSimplex u H, a i.succ : ℕ) : ℝ) /
        H ^ (m+2)) / (M H * H / H ^ (m+2))) atTop
      (𝓝 (w i / v i / (m + 2))) := by
    have h := ((joined_tendsto_coordinateMoment u hu i.succ).const_mul (K : ℝ)).const_mul (w i)
    have h' := h.div hM hden.ne'
    have hl : w i * ((K : ℝ) * simplexDensity (Fin.cons (u i.succ) u)) /
        ((K : ℝ) * simplexDensity u) = w i / v i / (m + 2) := by
      have hp : 0 < ∏ j, v j := Finset.prod_pos (fun j _ => hv j)
      simp only [u, simplexDensity, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
        div_div]
      rw [show (m + 2).factorial = (m + 2) * (m + 1).factorial by rw [Nat.factorial_succ]]
      push_cast
      field_simp [hκ.ne', (hv i).ne', hK'.ne', hp.ne']
    rw [hl] at h'
    apply h'.congr
    intro H
    simp only [Pi.div_apply, ← mul_div_assoc, show m + 1 + 1 = m + 2 by omega]
  have ht := tendsto_finsetSum Finset.univ (fun i _ => hlim i)
  rw [← Finset.sum_div] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
  have hm : 0 < M H := by
    unfold M
    exact_mod_cast upperRows_pos hK hκ hv hH
  have hsum (i : Fin m) :
      (∑ a : UpperRows K κ v H, (a.2.1 i.succ : ℝ)) =
        (K : ℝ) * ((∑ a ∈ strictWeightedSimplex u H, a i.succ : ℕ) : ℝ) := by
    simp only [UpperRows, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sum]
    rw [Finset.sum_coe_sort (strictWeightedSimplex u H) (fun a => (a i.succ : ℝ))]
  unfold upperWeightedRowMean transverseWeight
  simp only [InterpolationMatrix.exponentVector_apply]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.mul_sum, hsum]

  change _ = w i * ((K : ℝ) * ((∑ a ∈ strictWeightedSimplex u H, a i.succ : ℕ) : ℝ)) / (M H * H)
  field_simp
