import OrdinaryAllowances
import JoinedComparison
import OrdinaryError

namespace PiClose
open Real Filter OAI.PiExponent
open scoped Topology BigOperators

noncomputable def ordinaryAnalyticCost (m t : ℝ) : ℝ :=
  let A := ordinaryA m t
  let V := 1 + exp t
  let κ := ordinaryKappa m t
  let K := (ordinaryK m t : ℝ)
  2 * A^2 / (log 2 * (m + 2)) + log 2 / (κ * (m + 2)) +
    2 * (log (256 * K^2) + V) / m^2

theorem ordinary_volume_ratio {m : ℕ} {t : ℝ} (h : OrdinaryRegular m t)
    (x : Fin m → ℝ) (hx : ∀ i, 0 < x i) :
    upperVolumeRatio (ordinaryK m t) (ordinaryKappa m t) (ordinaryK m t) x
      (fun i => ordinaryU m t * x i) = 1 / 2 := by
  have hu := ordinary_U_pos h.m_pos.le (t := t)
  have hk : (0 : ℝ) < ordinaryK m t := by exact_mod_cast h.K_pos
  have heq (i : Fin m) : x i / (ordinaryU m t * x i) = (ordinaryU m t)⁻¹ := by
    field_simp [(hx i).ne']
  unfold upperVolumeRatio ordinaryKappa
  simp only [heq, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, Real.rpow_natCast]
  field_simp

theorem ordinary_joined_bound {m : ℕ} {t : ℝ} (h : OrdinaryRegular m t)
    (p : Fin m → ℤ) (q : Fin m → ℕ)
    (hq : ∀ i, 1 ≤ q i)
    (hx : ∀ i, (m : ℝ)^2 ≤ upperRoundedWeights q i)
    (happrox : ∀ i, |Real.pi - (p i : ℝ) / q i| ≤ (q i : ℝ)^(-(1 + exp t)))
    (hminors :
      JoinedCofinalMinors (ordinaryK m t) (ordinaryKappa m t) (ordinaryK m t)
        (fun i => ordinaryU m t * upperRoundedWeights q i) (upperRoundedWeights q)
        (fun i => approximatePeriod (p i) (q i)) 2
        (1 + 30 * t * log ((m : ℝ) + 1) / m) (2 / ((m : ℝ) + 2))) :
    ordinaryA m t ≤ 2 + ordinaryError (m : ℝ) t (ordinaryKappa m t) := by
  let x := upperRoundedWeights q
  let V := 1 + exp t
  let u := ordinaryU m t
  let κ := ordinaryKappa m t
  let K := ordinaryK m t
  let A := ordinaryA m t
  let v := fun i => u * x i
  let R : NNReal := 32 * K
  let G := 1 + 30 * t * log ((m : ℝ) + 1) / m
  let P := 2 / ((m : ℝ) + 2)
  let W := (m : ℝ) / (((m : ℝ) + 2) * u)
  let L := 6 * u / κ
  have hm₀ := h.m_pos
  have hK := h.K_pos
  have hκ : 0 < κ := zero_lt_one.trans_le h.kappa_large
  have hu : 0 < u := ordinary_U_pos hm₀.le
  have hK₀ : (0 : ℝ) < K := by exact_mod_cast hK
  have hV : 0 < V := by positivity
  have hA : 0 < A := by dsimp [A, ordinaryA]; positivity
  have hx₀ (i) : 0 < x i := (sq_pos_of_pos hm₀).trans_le (hx i)
  have hv (i) : 0 < v i := mul_pos hu (hx₀ i)
  have hr := ordinary_volume_ratio h x hx₀
  have hAident : (K : ℝ) * A ^ m / V ^ m = 1 := by
    simpa only [Real.rpow_natCast] using ordinary_A_power_identity hm₀ hK
  have hR : (R : ℝ) = 32 * (K : ℝ) := by simp [R]
  have hrad : 16 * (K : ℝ) < R := by rw [hR]; linarith
  have hL : 0 ≤ L := by positivity
  have hclear (i) : 6 * v i / κ ≤ L * x i := by dsimp [v, L]; ring_nf; rfl
  have hraw := joined_ordinary (K := K) (κ := κ) (w₀ := K) (J := 2)
    (A := A) (xmin := (m : ℝ)^2) (νmax := V) (L := L) (G₀ := G) (P₀ := P)
    p q (fun _ => V) v R hK hκ hv hK₀ (by norm_num) hA hrad (sq_pos_of_pos hm₀)
    hx hq (fun _ => hV) hV.le (fun _ => le_rfl) happrox hL hclear hminors
  have hrow (B : ℝ) : joinedRowLimit v (fun i => B * x i) = B * W := by
    have hs (i) : B * x i / v i = B / u := by dsimp [v]; field_simp [(hx₀ i).ne']
    unfold joinedRowLimit W
    simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hW : joinedRowLimit v x = W := by simpa using hrow 1
  have hcost : joinedAnalyticCost K κ K v x (fun _ => V) R 2 A ((m : ℝ)^2) V =
      ordinaryAnalyticCost m t := by
    have hcollision : radiusCollisionCost R K = log 2 / 2 := by
      rw [hR, paper_fixed_radius_collision hK]
    have hsimplex : (K : ℝ) * A ^ (m + 2) /
        (2 * (log 2 / 2) * (1 / 2) * ((m : ℝ) + 2) * V ^ m) =
        2 * A^2 / (log 2 * ((m : ℝ) + 2)) := by
      rw [pow_add, ← mul_assoc]
      rw [div_eq_one_iff_eq (pow_ne_zero _ hV.ne')] at hAident
      rw [hAident]
      have hl : log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp
    have hcircle : 8 * (K : ℝ) * R = 256 * (K : ℝ)^2 := by rw [hR]; ring
    unfold joinedAnalyticCost ordinaryAnalyticCost
    dsimp only
    rw [hcollision, hr, hcircle, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hsimplex]
    ring
  have hrad' : (R : ℝ) / K = 32 := by rw [hR, mul_div_assoc, div_self hK₀.ne', mul_one]
  change A ≤ G + joinedRowLimit v (fun i => V * x i) - joinedRowLimit v x +
    L * (G - joinedRowLimit v x) + joinedAnalyticCost K κ K v x (fun _ => V) R 2 A ((m : ℝ)^2) V +
    (R : ℝ) / K * P at hraw
  rw [hW, hrow, hcost, hrad'] at hraw
  have hscalar := h.scalarBounds
  change G + (V * W - W) + ordinaryAnalyticCost m t + 32 * P + L * (G - W) ≤
    2 + ordinaryError (m : ℝ) t κ at hscalar
  linarith only [hraw, hscalar]

end PiClose