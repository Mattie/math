import MeanInterpolation

namespace PiClose

noncomputable section

open scoped Topology
open Filter Set

variable {m K : ℕ} {v : Fin (m + 1) → ℚ}
  {J : Fin K → MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] MvPowerSeries (Fin (m + 1)) ℂ}

/-- Telescope on an equally spaced rational partition of the weight interval. -/
theorem meanDegree_transport {L : Type*} {l : Filter L} {H : L → ℚ}
    {x : Fin m → ℚ} {a z : ℚ} (ha : 0 < a) (haz : a ≤ z)
    (b : ∀ u : Set.Icc a z, ∀ T : ℚ, MeanCutoffBasis J v (Fin.cases u.val x) T)
    (hH : Tendsto (fun j => (H j : ℝ)) l atTop)
    (f F : ℚ → ℝ)
    (hF : ∀ u t, a ≤ u → u ≤ t → t ≤ z →
      ((t : ℝ) - (u : ℝ)) * f t ≤ F t - F u)
    (hf : ∀ u : Set.Icc a z, ∀ η > 0,
      ∀ᶠ j in l, meanPower (b u (H j)) 0 ≤ (u.val : ℝ) * (f u.val + η))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in l, meanDegree (b ⟨z, haz, le_rfl⟩ (H j)) - meanDegree (b ⟨a, le_rfl, haz⟩ (H j)) ≤ F z - F a + ε := by
  let len : ℝ := (z : ℝ) - (a : ℝ)
  have hlen : 0 ≤ len := sub_nonneg.mpr (by exact_mod_cast haz)
  let η := ε / (2 * (len + 1))
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * len * |f a - f z| / ε + 1)
  have hN' : (0 : ℝ) < N := by
    have hp : 0 ≤ 2 * len * |f a - f z| / ε := by positivity
    linarith
  have hNQ : (0 : ℚ) < N := by exact_mod_cast hN'
  let δ : ℚ := (z - a) / N
  have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr haz) hNQ.le
  have hδR : 0 ≤ (δ : ℝ) := by exact_mod_cast hδ
  let g (k : ℕ) : ℚ := a + δ * k
  have hg0 : g 0 = a := by simp [g]
  have hgN : g N = z := by
    dsimp [g, δ]
    field_simp
    ring
  have hgs (k : ℕ) : g (k + 1) = g k + δ := by simp [g, Nat.cast_add]; ring
  have hgm : Monotone g := by
    intro i j hij
    have hijQ : (i : ℚ) ≤ j := by exact_mod_cast hij
    exact add_le_add_right (mul_le_mul_of_nonneg_left hijQ hδ) _
  have hlenN : (δ : ℝ) * N = len := by
    dsimp [δ, len]
    push_cast
    field_simp
  have hηlen : len * η ≤ ε / 2 := by
    dsimp [η]
    rw [← mul_div_assoc, div_le_iff₀ (show 0 < 2 * (len + 1) by linarith)]
    nlinarith
  have hmesh : (δ : ℝ) * (f a - f z) ≤ ε / 2 := by
    have habs := le_abs_self (f a - f z)
    have hbound : 2 * len * |f a - f z| < (N : ℝ) * ε :=
      (div_lt_iff₀ hε).mp (by linarith)
    have hδabs : (δ : ℝ) * |f a - f z| < ε / 2 := by
      apply (mul_lt_mul_iff_left₀ hN').mp
      calc
        ((δ : ℝ) * |f a - f z|) * N = len * |f a - f z| := by
          rw [mul_right_comm, hlenN]
        _ < (ε / 2) * (N : ℝ) := by linarith
    exact (mul_le_mul_of_nonneg_left habs hδR).trans hδabs.le
  let gI (k : ℕ) (hk : k ≤ N) : Set.Icc a z :=
    ⟨g k, by rw [← hg0]; exact hgm (Nat.zero_le _), by rw [← hgN]; exact hgm hk⟩
  have hgI0 (hk : 0 ≤ N) : gI 0 hk = ⟨a, le_rfl, haz⟩ := Subtype.ext hg0
  have hgIN : gI N le_rfl = ⟨z, haz, le_rfl⟩ := Subtype.ext hgN
  have hInd : ∀ k (hk : k ≤ N),
      ∀ᶠ j in l, meanDegree (b (gI k hk) (H j)) - meanDegree (b ⟨a, le_rfl, haz⟩ (H j)) ≤
        F (g k) - F a + (δ : ℝ) * (f a - f (g k)) + (δ : ℝ) * k * η := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact Filter.Eventually.of_forall (fun j => by rw [hg0, hgI0 hk]; simp)
    | succ k ih =>
      intro hk
      have hk' : k ≤ N := by omega
      have h₁ : a ≤ g k := by rw [← hg0]; exact hgm (Nat.zero_le _)
      have h₂ : g (k + 1) ≤ z := by rw [← hgN]; exact hgm hk
      have h₃ := hgm (Nat.le_succ k)
      have hgpos : 0 < g k := ha.trans_le h₁
      have hgposR : (0 : ℝ) < g k := by exact_mod_cast hgpos
      have hΔ : (g (k + 1) : ℝ) - (g k : ℝ) = δ := by
        exact_mod_cast (show g (k + 1) - g k = δ by rw [hgs]; ring)
      have hsec := hF (g k) (g (k + 1)) h₁ h₃ h₂
      rw [hΔ] at hsec
      filter_upwards [ih hk', hf (gI k hk') η hη,
        hH.eventually_gt_atTop (0 : ℝ)] with j hj hj' hjH
      have hstep := meanDegree_weight_step (b (gI k hk') (H j)) (b (gI (k + 1) hk) (H j))
        hgpos (by exact_mod_cast hjH.le)
      change _ ≤ ((g (k + 1) : ℝ) - (g k : ℝ)) / (g k : ℝ) *
        meanPower (b (gI k hk') (H j)) 0 at hstep
      rw [hΔ] at hstep
      have hstep' := hstep.trans (mul_le_mul_of_nonneg_left hj' (div_nonneg hδR hgposR.le))
      have hE : ((δ : ℝ) / (g k : ℝ)) * ((g k : ℝ) * (f (g k) + η)) =
          (δ : ℝ) * (f (g k) + η) := by field_simp
      rw [hE] at hstep'
      push_cast
      linarith
  filter_upwards [hInd N le_rfl] with j hj
  rw [hgIN, hgN, hlenN] at hj
  linarith

end

end PiClose
