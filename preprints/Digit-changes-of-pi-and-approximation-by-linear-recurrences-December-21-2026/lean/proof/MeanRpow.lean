import MeanTransport

namespace PiClose

noncomputable section

open scoped Topology
open Filter Set

theorem meanRpow_secant_lower {p C a b : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hC : 0 ≤ C) (ha : 0 < a) (hab : a ≤ b) :
    (b - a) * (C * p * b ^ p / b) ≤ C * b ^ p - C * a ^ p := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  have hder (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun x : ℝ => C * x ^ p) (C * p * x ^ (p - 1)) x := by
    simpa only [mul_assoc] using
      (Real.hasDerivAt_rpow_const (x := x) (p := p) (Or.inl hx.ne')).const_mul C
  have hcont : ContinuousOn (fun x : ℝ => C * x ^ p) (Icc a b) :=
    fun x hx => (hder x (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨x, hx, hxe⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => C * x ^ p)
    (fun x => C * p * x ^ (p - 1)) hab hcont (fun x hx => hder x (ha.trans hx.1))
  have hxpos := ha.trans hx.1
  have hb := ha.trans hab
  have hcmp := Real.rpow_le_rpow_of_nonpos hxpos hx.2.le (sub_nonpos.mpr hp1)
  have hmul := mul_le_mul_of_nonneg_left hcmp (mul_nonneg hC hp)
  rw [hxe, Real.rpow_sub hb, Real.rpow_one, ← mul_div_assoc] at hmul
  exact (mul_comm _ _).le.trans ((le_div_iff₀ (sub_pos.mpr hab)).mp hmul)

variable {m K : ℕ} {v : Fin (m + 1) → ℚ}
  {J : Fin K → MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] MvPowerSeries (Fin (m + 1)) ℂ}

def meanSlope (m : ℕ) (C : ℝ) (u : ℚ) : ℝ :=
  C * (u : ℝ) ^ (1 / (m + 1 : ℝ))

/-- The change of mean degree from the initial weight to the final weight. -/
theorem meanDegree_transport_rpow {L : Type*} {l : Filter L} {H : L → ℚ}
    {x : Fin m → ℚ} {a z : ℚ} (ha : 0 < a) (haz : a ≤ z)
    (b : ∀ u : Set.Icc a z, ∀ T : ℚ, MeanCutoffBasis J v (Fin.cases u.val x) T)
    (hH : Tendsto (fun j => (H j : ℝ)) l atTop)
    (hK : 0 < K) (hx : ∀ i, 0 < x i) (hv : ∀ i, 0 < v i) {C : ℝ} (hC : 0 < C)
    (h : ∀ u, a ≤ u → u ≤ z → MeanInterpolation J v (Fin.cases u x) (meanSlope m C u))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in l, meanDegree (b ⟨z, haz, le_rfl⟩ (H j)) - meanDegree (b ⟨a, le_rfl, haz⟩ (H j)) ≤
      (m + 1 : ℝ) / (m + 2 : ℝ) * (meanSlope m C z - meanSlope m C a) + ε := by
  let N : ℝ := m + 1
  let D : ℝ := m + 2
  have hN : 0 < N := by dsimp [N]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  let F (u : ℚ) := N / D * meanSlope m C u
  let f (u : ℚ) := meanSlope m C u / D / (u : ℝ)
  have hF : ∀ u t, a ≤ u → u ≤ t → t ≤ z →
      ((t : ℝ) - (u : ℝ)) * f t ≤ F t - F u := by
    intro u t hau hut _
    have hu : (0 : ℝ) < u := by exact_mod_cast ha.trans_le hau
    have ht : (0 : ℝ) < t := hu.trans_le (by exact_mod_cast hut)
    have hp : 1 / N ≤ 1 := by
      rw [div_le_iff₀ hN]
      dsimp [N]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hs := meanRpow_secant_lower (one_div_nonneg.mpr hN.le) hp
      (mul_nonneg (div_nonneg hN.le hD.le) hC.le) hu
      (show (u : ℝ) ≤ t by exact_mod_cast hut)
    dsimp [f, F, meanSlope]
    convert hs using 1 <;> field_simp <;> ring
  have hf : ∀ u : Set.Icc a z, ∀ η > 0,
      ∀ᶠ j in l, meanPower (b u (H j)) 0 ≤ (u.val : ℝ) * (f u.val + η) := by
    rintro ⟨u, hau, huz⟩ η hη
    have hu := ha.trans_le hau
    have huR : (0 : ℝ) < u := by exact_mod_cast hu
    have hs : 0 < meanSlope m C u := mul_pos hC (Real.rpow_pos_of_pos huR _)
    have hw : ∀ i, (0 : ℚ) < Fin.cases u x i := Fin.cases hu hx
    filter_upwards [(h u hau huz).power_bound (b ⟨u, hau, huz⟩) hw hv hs hK hH 0 (mul_pos huR hη)]
      with j hj
    convert hj using 1
    dsimp [f, D]
    push_cast
    field_simp
    ring
  filter_upwards [meanDegree_transport ha haz b hH f F hF hf hε] with j hj
  simpa only [F, N, D, mul_sub] using hj

end

end PiClose
