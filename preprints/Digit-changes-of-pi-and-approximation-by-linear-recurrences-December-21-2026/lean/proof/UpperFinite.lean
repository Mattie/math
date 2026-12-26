import UpperBudget

open scoped BigOperators
open OAI.PiExponent OAI.PiExponent.Collision OAI.PiExponent.AnalyticCollision
open OAI.PiExponent.MatrixTranslation

namespace PiClose

noncomputable def radiusCollisionCost (R : ℝ) (K : ℕ) : ℝ :=
  Real.log (R / (16 * (K : ℝ))) / 2

theorem radiusCollisionCost_pos {R : ℝ} {K : ℕ} (hK : 0 < K)
    (hR : 16 * (K : ℝ) < R) :
    0 < radiusCollisionCost R K := by
  unfold radiusCollisionCost
  apply div_pos _ (by norm_num)
  apply Real.log_pos
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  apply (lt_div_iff₀ (by positivity)).2
  linarith

theorem periodDet_collision_exp
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {m : ℕ}
    (group : ι → κ) (g : κ → Fin m →₀ ℕ)
    (j s l : ι → ℕ) (a : ι → Fin m → ℕ) (K : ℕ) (R : NNReal)
    (hK : 0 < K) (hR : 16 * (K : ℝ) < R) (hj : ∀ i, j i < K) :
    ‖Matrix.det (fun i k => rowTest (s i) (fun t =>
      PeriodAnalytic.columnFunction (l k) (a k) (g (group i))
        ((j i : ℂ) * periodDirection + Complex.log (1 + t))))‖ ≤
      Real.exp (-(radiusCollisionCost R K) *
        (∑ b, (multiplicity Finset.univ group b : ℝ) ^ 2) +
        (R : ℝ) * ∑ k, (l k : ℝ) +
        (∑ k, (∑ i, a k i : ℕ) : ℕ) * Real.log (2 * R) +
        (∑ i, (s i : ℝ)) * Real.log 2 +
        (Fintype.card ι : ℝ) * (Real.log (Fintype.card ι) +
          radiusCollisionCost R K + Real.log 2)) := by
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hRp : (0 : ℝ) < R := zero_lt_one.trans_le hR1
  let D : ι → ℝ := fun k => Real.exp ((R : ℝ) * l k +
    ((∑ i, a k i : ℕ) : ℝ) * Real.log (2 * R))
  have hb := translated_radius_bound group
    (fun b k => PeriodAnalytic.columnFunction (l k) (a k) (g b))
    (fun i => (j i : ℂ) * periodDirection) s R (by exact_mod_cast hRp) (8 * K)
    (by positivity) (by linarith) D (fun _ => Real.exp_nonneg _)
    (fun b k => PeriodAnalytic.differentiable_columnFunction _ _ _)
    (fun b k z hz => norm_columnFunction_le_exp_degree _ _ _ hR1
      (by simpa only [Metric.mem_sphere, dist_zero_right] using hz.le))
    (fun i => periodCenter_add_le (hj i))
  refine hb.trans ?_
  have hq : 2 * (8 * (K : ℝ)) / (R : ℝ) = Real.exp (-(2 * radiusCollisionCost R K)) := by
    have h : 0 < (16 * (K : ℝ)) := by positivity
    have he : -(2 * radiusCollisionCost R K) = -Real.log ((R : ℝ) / (16 * K)) := by
      unfold radiusCollisionCost
      ring
    rw [he, Real.exp_neg, Real.exp_log (div_pos hRp h), inv_div]
    ring
  rw [hq]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (factorial_le_exp_card_log (Fintype.card ι))
        (Finset.prod_nonneg (fun _ _ => Real.exp_nonneg _))) (by positivity))
      (by positivity)).trans
  rw [← Real.exp_sum, ← Real.exp_nat_mul, ← Real.exp_log (by norm_num : (0 : ℝ) < 2),
    ← Real.exp_nat_mul (Real.log 2)]
  simp only [← Real.exp_add, Nat.cast_add, Nat.cast_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  apply Real.exp_le_exp.mpr
  simp only [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hC := twice_collision_count_eq group
  push_cast at hC
  nlinarith only [congrArg (fun z : ℝ => radiusCollisionCost R K * z) hC]

theorem sameMinor_finite_analytic
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (r : Fin m → ℂ) (j s l : ι → ℕ) (β : ι → Fin m →₀ ℕ) (α : ι → Fin m → ℕ)
    (x w : Fin m → ℝ) (K : ℕ) (R : NNReal) (H B A E xmin : ℝ)
    (hM : 0 < Fintype.card ι) (hH : 0 < H)
    (hK : 0 < K) (hR : 16 * (K : ℝ) < R) (hj : ∀ i, j i < K)
    (hxmin : 0 < xmin) (hx : ∀ i, xmin ≤ x i)
    (hB : 0 ≤ B) (hcol : ∀ k, (∑ i, x i * (α k i : ℝ)) ≤ B)
    (hE : Real.log 2 ≤ E)
    (herr : ∀ i u, ‖(j i : ℂ) * (r u - periodDirection)‖ ≤
      Real.exp (E - Real.log 2 - w u))
    (hne : Matrix.det (fun i k => fullPeriodEntry r (j i) (s i) (l k) (β i) (α k)) ≠ 0) :
    let S := transverseIndices x B
    let M := (Fintype.card ι : ℝ)
    let c := radiusCollisionCost R K
    Real.log ‖Matrix.det (fun i k => fullPeriodEntry r (j i) (s i) (l k) (β i) (α k))‖ /
        (M * H) ≤
      (-A * M + (∑ i, transverseWeight w (β i)) +
        (∑ g ∈ S, (max (A - transverseWeight w g) 0) ^ 2 / (4 * c)) +
        (R : ℝ) * ∑ k, (l k : ℝ) +
        (∑ k, (∑ i, α k i : ℕ) : ℕ) * Real.log (2 * R) +
        (∑ i, (s i : ℝ)) * Real.log 2 + M * E * (B / xmin) +
        M * (Real.log M + c + Real.log 2)) / (M * H) + Real.log (S.card : ℝ) / H := by
  dsimp only
  let S := transverseIndices x B
  let M := (Fintype.card ι : ℝ)
  let c := radiusCollisionCost R K
  let P := (R : ℝ) * ∑ k, (l k : ℝ)
  let Q := (∑ k, (∑ i, α k i : ℕ) : ℕ) * Real.log (2 * R)
  let L := (∑ i, (s i : ℝ)) * Real.log 2
  let D := ∑ g ∈ S, (max (A - transverseWeight w g) 0) ^ 2 / (4 * c)
  let T := -A * M + (∑ i, transverseWeight w (β i)) + D +
    P + Q + L + M * E * (B / xmin) + M * (Real.log M + c + Real.log 2)
  change _ ≤ T / (M * H) + Real.log (S.card : ℝ) / H
  have hxpos (i : Fin m) := hxmin.trans_le (hx i)
  have hc : 0 < c := radiusCollisionCost_pos hK hR
  have hm : 0 < M := by
    unfold M
    exact_mod_cast hM
  have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨0, (mem_transverseIndices x B hxpos 0).2
    (by simpa using hB)⟩
  let scalar (f : ι → S) := ∏ i, periodScalar r (j i) (β i) (f i).1
  let det (f : ι → S) := Matrix.det (fun i k => rowTest (s i) (fun t =>
    PeriodAnalytic.columnFunction (l k) (α k) (f i).1
      ((j i : ℂ) * periodDirection + Complex.log (1 + t))))
  have hexp := fullPeriodDet_translate r j s l β α S (fun i k =>
    periodMonomial_support_subset _ _ _ _ _ _ hxpos (hcol k))
  refine DeterminantAnalyticBound.log_norm_sum_le (fun f => scalar f * det f) _
    hM hH (by exact_mod_cast hSpos) ?_ hexp hne ?_
  · rw [Fintype.card_fun, Fintype.card_coe]
    norm_cast
  · intro f
    have hscalar : ‖scalar f‖ ≤ Real.exp (
        (∑ i, transverseWeight w (β i)) - (∑ i, transverseWeight w (f i).1) +
          M * E * (B / xmin)) := by
      unfold scalar
      rw [norm_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ =>
        norm_periodScalar_le r (j i) (β i) (f i).1 w x hxmin hx
          ((mem_transverseIndices x B hxpos _).mp (f i).2) hE (herr i))).trans ?_
      rw [← Real.exp_sum]
      apply Real.exp_le_exp.mpr
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, M]
      ring_nf
      rfl
    have hd := periodDet_collision_exp f Subtype.val j s l α K R hK hR hj
    have hsq := square_deficit_bound f (fun g : S => transverseWeight w g.1) (A := A) hc
    have hD : (∑ g : S, (max (A - transverseWeight w g.1) 0) ^ 2 / (4 * c)) = D :=
      Finset.sum_coe_sort S (fun g => (max (A - transverseWeight w g) 0) ^ 2 / (4 * c))
    rw [hD] at hsq
    have ht : M * H * (T / (M * H)) = T := mul_div_cancel₀ _ (mul_ne_zero hm.ne' hH.ne')
    change _ ≤ Real.exp (M * H * (T / (M * H)))
    rw [ht, norm_mul]
    apply (mul_le_mul hscalar hd (norm_nonneg _) (Real.exp_nonneg _)).trans
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp only [T, P, Q, L, D, c, M]
    dsimp only [D, c] at hsq
    linarith only [hsq]

end PiClose




