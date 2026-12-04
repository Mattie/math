import LambertGap.CutoffOrigin

/-! Analytic constants for the unequal-border shape at height `160n`. -/

namespace LambertGap.UnequalCutoff

noncomputable section

open LambertGap.Cutoff (collisionCost integral_of_quadratic intervalCount piLower piLower_lt)

private def v : ℝ := 9 / 160
private def w : ℝ := 8 / 160
private def x : ℝ := 3 / 160
private def y : ℝ := 5 / 160

def decayConstant : ℝ :=
  ((1 + w) ^ 3 + (1 + v) ^ 3) / 6 + (x * (1 + w) ^ 2 + y * (1 + v) ^ 2) / 2 +
    w * v + (w + v) / 2 + 1 / 6

def infinityConstant : ℝ :=
  (x + w) * (y + v) + (x + w + y + v) / 2 + 1 / 3 -
    (x * w ^ 2 + y * v ^ 2) / 2 - (w ^ 3 + v ^ 3) / 6

theorem decayConstant_eq : decayConstant = 1965199 / 3072000 := by
  norm_num [decayConstant, v, w, x, y]

theorem infinityConstant_eq : infinityConstant = 427367 / 1024000 := by
  norm_num [infinityConstant, v, w, x, y]

/-- On the integration interval `[0, 1 + y]`, the unclipped expression
`1 + y - k` is nonnegative. -/
def originIntegrand (x y k : ℝ) : ℝ :=
  let u := min 1 (1 + y - k)
  let d := min k (min u ((u + x) / 2))
  (u - d) ^ 2 / 2 + x * (u - d) + d ^ 2 / 2

def originCore (x y : ℝ) : ℝ := ∫ k in (0 : ℝ)..(1 + y), originIntegrand x y k

def originConstant : ℝ :=
  max (originCore x y) (originCore y x) -
    ((1 + x) * w ^ 2 + (1 + y) * v ^ 2) / 2 - (w ^ 3 + v ^ 3) / 3

private theorem originCore_forward_eq : originCore x y = 131017 / 1024000 := by
  let f := originIntegrand x y
  have hc : Continuous f := by
    unfold f originIntegrand
    fun_prop
  have i₁ := integral_of_quadratic f 1 (-163 / 160) (83 / 160) 0 (1 / 32) (by norm_num)
    (by
      intro k hk
      rcases hk with ⟨hlo, hhi⟩
      dsimp [f, originIntegrand, x, y]
      simp only [min_def]
      split_ifs <;> linarith)
  have i₂ := integral_of_quadratic f (5 / 2) (-21 / 10) (5643 / 10240)
    (1 / 32) (7 / 20) (by norm_num)
    (by
      intro k hk
      rcases hk with ⟨hlo, hhi⟩
      dsimp [f, originIntegrand, x, y]
      simp only [min_def]
      split_ifs <;> first | linarith | (ring_nf; nlinarith))
  have i₃ := integral_of_quadratic f (1 / 4) (-21 / 40) (14103 / 51200)
    (7 / 20) (81 / 80) (by norm_num)
    (by
      intro k hk
      rcases hk with ⟨hlo, hhi⟩
      dsimp [f, originIntegrand, x, y]
      simp only [min_def]
      split_ifs <;> (try linarith) <;> ring_nf <;> nlinarith)
  have i₄ := integral_of_quadratic f (1 / 2) (-33 / 32) (1089 / 2048)
    (81 / 80) (33 / 32) (by norm_num)
    (by
      intro k hk
      rcases hk with ⟨hlo, hhi⟩
      dsimp [f, originIntegrand, x, y]
      simp only [min_def]
      split_ifs <;> linarith)
  have j₁ := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hc.intervalIntegrable 0 (1 / 32)) (hc.intervalIntegrable (1 / 32) (7 / 20))
  have j₂ := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hc.intervalIntegrable 0 (7 / 20)) (hc.intervalIntegrable (7 / 20) (81 / 80))
  have j₃ := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hc.intervalIntegrable 0 (81 / 80)) (hc.intervalIntegrable (81 / 80) (33 / 32))
  change (∫ k in (0 : ℝ)..(1 + y), f k) = _
  rw [show 1 + y = 33 / 32 by norm_num [y], ← j₃, ← j₂, ← j₁, i₁, i₂, i₃, i₄]
  norm_num

theorem originConstant_ge : 614107 / 4915200 ≤ originConstant := by
  unfold originConstant
  calc
    614107 / 4915200 = 131017 / 1024000 -
        ((1 + x) * w ^ 2 + (1 + y) * v ^ 2) / 2 - (w ^ 3 + v ^ 3) / 3 := by
      norm_num [v, w, x, y]
    _ ≤ _ := by
      rw [← originCore_forward_eq]
      exact sub_le_sub_right (sub_le_sub_right (le_max_left _ _) _) _

private def rowCollision (t : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..t,
    (collisionCost (intervalCount 0 v t z + intervalCount (v + x) (v + x + 1 + w) t z) : ℝ)

private def colCollision (t : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..t,
    (collisionCost (intervalCount 0 w t z + intervalCount (w + y) (w + y + 1 + v) t z) : ℝ)

private def highLength (t : ℝ) : ℝ :=
  min (1 + w) (max (x + 1 + w - t) 0) + min (1 + v) (max (y + 1 + v - t) 0)

/-- The signed cyclotomic integral before the factor `6 / π²`. -/
def signedIntegral : ℝ :=
  ∫ t in (0 : ℝ)..(y + 1 + v),
    t * min (highLength t) (min (1 - rowCollision t) (1 - colCollision t))

def cutoff : ℝ :=
  (originConstant + decayConstant - 6 * signedIntegral / Real.pi ^ 2) /
    (infinityConstant + decayConstant)

/-- The independent certificate's rational upper bound suffices for the paper's
exact threshold. The integral enclosure is the hypothesis. -/
theorem cutoff_gt_of_integral_le (hI : signedIntegral ≤ 259918 / 1000000) :
    233 / 406 < cutoff := by
  rw [cutoff, decayConstant_eq, infinityConstant_eq]
  have hp : 0 < piLower := by norm_num [piLower]
  have hps : piLower ^ 2 ≤ Real.pi ^ 2 := by nlinarith [piLower_lt]
  have hdiv : 6 * signedIntegral / Real.pi ^ 2 ≤ 6 * (259918 / 1000000) / piLower ^ 2 :=
    (div_le_div_of_nonneg_right (by linarith) (sq_nonneg Real.pi)).trans
      (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hp) hps)
  have hmargin : (233 / 406 : ℝ) <
      (614107 / 4915200 + 1965199 / 3072000 - 6 * (259918 / 1000000) / piLower ^ 2) /
        (427367 / 1024000 + 1965199 / 3072000) := by
    norm_num [piLower]
  exact hmargin.trans_le (div_le_div_of_nonneg_right
    (by linarith [originConstant_ge]) (by norm_num))

end

end LambertGap.UnequalCutoff
