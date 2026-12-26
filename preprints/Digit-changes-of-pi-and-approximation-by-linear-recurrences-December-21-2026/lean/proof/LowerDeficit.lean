import LowerCost
import UpperRows

namespace PiClose

open scoped BigOperators Topology
open OAI.PiExponent Filter

def lowerSimplexWeight {d : ℕ} (w : Fin d → ℝ) (a : Fin d → ℕ) : ℝ :=
  ∑ i, w i * (a i : ℝ)

theorem lower_linear_deficit_le_count {d : ℕ} (w : Fin d → ℝ) (hw : ∀ i, 0 < w i)
    (τ : ℝ) :
    (∑ a ∈ realWeightedSimplex w τ, max (τ - lowerSimplexWeight w a) 0) ≤
      ((realWeightedSimplex (Fin.cons 1 w) τ).card : ℝ) := by
  classical
  let S := realWeightedSimplex w τ
  let Q (a : Fin d → ℕ) := Finset.range (⌊τ - lowerSimplexWeight w a⌋₊ + 1)
  let F (p : (Σ _ : Fin d → ℕ, ℕ)) : Fin (d + 1) → ℕ := Fin.cons p.2 p.1
  have hc : (S.sigma Q).card ≤ (realWeightedSimplex (Fin.cons 1 w) τ).card := by
    apply Finset.card_le_card_of_injOn F
    · intro p hp
      obtain ⟨hpS, hpQ⟩ := Finset.mem_sigma.mp hp
      have ht : 0 ≤ τ - lowerSimplexWeight w p.1 :=
        sub_nonneg.mpr ((mem_realWeightedSimplex hw).mp hpS)
      have hn : p.2 ≤ ⌊τ - lowerSimplexWeight w p.1⌋₊ :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hpQ)
      have hn' := (Nat.le_floor_iff ht).mp hn
      apply (mem_realWeightedSimplex (upper_finCons_pos (by norm_num) hw)).mpr
      rw [Fin.sum_univ_succ]
      simp only [F, Fin.cons_zero, Fin.cons_succ, one_mul]
      change (p.2 : ℝ) + lowerSimplexWeight w p.1 ≤ τ
      linarith
    · intro p _ q _ he
      have ha : p.1 = q.1 := funext fun i => congrFun he i.succ
      exact Sigma.ext ha (heq_of_eq (congrFun he 0))
  calc
    _ ≤ ∑ a ∈ S, ((Q a).card : ℝ) := by
      apply Finset.sum_le_sum
      intro a ha
      have ht : 0 ≤ τ - lowerSimplexWeight w a := sub_nonneg.mpr
        ((mem_realWeightedSimplex hw).mp ha)
      rw [max_eq_left ht]
      simp only [Q, Finset.card_range, Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one _).le
    _ = ((S.sigma Q).card : ℝ) := by rw [Finset.card_sigma, Nat.cast_sum]
    _ ≤ _ := by exact_mod_cast hc

theorem lower_label_deficit_le_count {m : ℕ} (K : ℕ) (w : ℝ) (x : Fin m → ℝ)
    (hw : 0 < w) (hx : ∀ a, 0 < x a) (τ : ℝ) :
    (∑ v ∈ Finset.range K ×ˢ realWeightedSimplex (InterpolationMatrix.columnWeights w x) τ,
            max (τ - lowerLabelWeight w x (v.1, v.2 0, fun a => v.2 a.succ)) 0) ≤
      (K : ℝ) * ((realWeightedSimplex (Fin.cons 1 (Fin.cons w x)) τ).card : ℝ) := by
  have hw' : InterpolationMatrix.columnWeights w x = Fin.cons w x := by
    funext i
    refine Fin.cases ?_ (fun a => ?_) i <;> rfl
  rw [hw', Finset.sum_product]
  simp only [lowerLabelWeight, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg K)
  convert lower_linear_deficit_le_count (Fin.cons w x) (upper_finCons_pos hw hx) τ using 1
  apply Finset.sum_congr rfl
  intro a _
  rw [lowerSimplexWeight, Fin.sum_univ_succ]
  rfl

noncomputable def lowerVolumeRatio {m : ℕ} (K : ℕ) (κ w : ℝ) (v x : Fin m → ℝ) : ℝ :=
  (K : ℝ) * (w / κ) * ∏ i, x i / v i

theorem lower_tendsto_deficit_bound {m K : ℕ} {κ w B : ℝ} {v x : Fin m → ℝ}
    (hK : 0 < K) (hκ : 0 < κ) (hw : 0 < w) (hB : 0 < B)
    (hv : ∀ a, 0 < v a) (hx : ∀ a, 0 < x a) :
    Tendsto (fun H : ℝ => (K : ℝ) * ((realWeightedSimplex (Fin.cons 1 (Fin.cons w x))
      (B * H)).card : ℝ) / ((upperRowCount K κ v H : ℝ) * H)) atTop
        (𝓝 ((K : ℝ) * B ^ (m + 2) / (lowerVolumeRatio K κ w v x * (m + 2)))) := by
  have hcoeff := tendsto_simplex (Fin.cons 1 (Fin.cons w x))
    (upper_finCons_pos (by norm_num) (upper_finCons_pos hw hx))
  have hBH : Tendsto (fun H : ℝ => B * H) atTop atTop := Tendsto.const_mul_atTop hB tendsto_id
  have hnum := (((hcoeff.comp hBH).const_mul (B ^ (m + 2))).const_mul (K : ℝ))
  have hden := tendsto_upperRowCount (K := K) hκ hv
  have hK' : 0 < (K : ℝ) := by exact_mod_cast hK
  have hratio := hnum.div hden (mul_pos hK' (simplexDensity_pos _
    (upper_finCons_pos hκ hv))).ne'
  have he :
      ((K : ℝ) * (B ^ (m + 2) * simplexDensity (Fin.cons 1 (Fin.cons w x)))) /
        ((K : ℝ) * simplexDensity (Fin.cons κ v)) =
      (K : ℝ) * B ^ (m + 2) / (lowerVolumeRatio K κ w v x * (m + 2)) := by
    simp only [simplexDensity, lowerVolumeRatio, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, one_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Finset.prod_div_distrib]
    have hvp : 0 < ∏ a, v a := Finset.prod_pos (fun a _ => hv a)
    have hxp : 0 < ∏ a, x a := Finset.prod_pos (fun a _ => hx a)
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast m.factorial_pos
    field_simp [hK'.ne', hκ.ne', hw.ne', hvp.ne', hxp.ne', hfac.ne']
    ring
  rw [he] at hratio
  apply hratio.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
  have hcount : (0 : ℝ) < upperRowCount K κ v H := by exact_mod_cast upperRows_pos hK hκ hv hH
  change (K : ℝ) * (B ^ (m + 2) * (((realWeightedSimplex (Fin.cons 1 (Fin.cons w x))
    (B * H)).card : ℝ) / (B * H) ^ (m + 2))) / ((upperRowCount K κ v H : ℝ) / H ^ (m + 1)) =
      (K : ℝ) * ((realWeightedSimplex (Fin.cons 1 (Fin.cons w x)) (B * H)).card : ℝ) /
        ((upperRowCount K κ v H : ℝ) * H)
  rw [mul_pow, pow_succ H (m + 1)]
  have hbpow : B ^ (m + 2) ≠ 0 := pow_ne_zero _ hB.ne'
  field_simp [hH.ne', hcount.ne', hbpow]


end PiClose
