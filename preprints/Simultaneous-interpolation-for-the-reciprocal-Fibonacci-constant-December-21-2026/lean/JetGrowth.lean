module

public import JetLinear
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity

@[expose] public section

open scoped PowerSeries BigOperators

namespace Thin

private theorem quarter_sum (n : ℕ) :
    (∑ i : Fin n, (1/4 : ℝ)^(n-(i : ℕ))) = (1-(1/4 : ℝ)^n)/3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have h : (∑ i : Fin n, (1/4 : ℝ)^(n.succ-((i.succ : Fin n.succ) : ℕ))) =
        ∑ i : Fin n, (1/4 : ℝ)^(n-(i : ℕ)) := by
      simp only [Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    rw [h, ih]
    simp only [Fin.val_zero, Nat.sub_zero, pow_succ]
    ring

theorem jet_abs_sum_quarter {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (f : Fin n → ℝ)
    (hf : ∀ i, |f i| ≤ T * (1/4 : ℝ)^(n-(i : ℕ))) :
    |∑ i, f i| ≤ T/3 := by
  calc
    _ ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, T * (1/4 : ℝ)^(n-(i : ℕ)) := Finset.sum_le_sum (fun i _ => hf i)
    _ = T * ((1-(1/4 : ℝ)^n)/3) := by rw [← Finset.mul_sum, quarter_sum]
    _ ≤ _ := by
      have hh : (1-(1/4 : ℝ)^n)/3 ≤ 1/3 := by
        have := pow_nonneg (by norm_num : 0 ≤ (1/4 : ℝ)) n
        linarith
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hh hT

/-- Majorize both lifted coefficient sequences. The scale ratio for the
denominator recurrence is uniformly bounded, and a weight absorbs the
scaling in the numerator convolution when the degree gap is at least D. -/
theorem jetLift_weight (q : ℝ) (a b c : ℝ⟦X⟧) (R U : ℝ) (D : ℕ) (W : ℕ → ℝ)
    (hR : 0 < R) (_hU : 0 ≤ U) (hW : ∀ n, 0 ≤ W n) (hW₀ : W 0 = 1)
    (hmono : Monotone W)
    (hsmall : ∀ n (i : Fin n), |q|^(i : ℕ) / |1-q^n| ≤ U)
    (hscale : ∀ n (i : Fin n), D ≤ n-(i : ℕ) → |q|^(i : ℕ) * W i ≤ W n)
    (ha : ∀ k > 0, |PowerSeries.coeff k a| ≤ (R/4)^k)
    (hb : ∀ k > 0, |PowerSeries.coeff k b| ≤ (R/4)^k)
    (hb₀ : ∀ k < D, PowerSeries.coeff k b = 0)
    (hc : ∀ k > 0, |PowerSeries.coeff k c| * U ≤ (R/4)^k)
    (n : ℕ) :
    |(jetLift q a b c n).1| ≤ R^n * W n ∧ |(jetLift q a b c n).2| ≤ R^n * W n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      simp [hW₀]
    have hT : 0 ≤ R^n * W n := mul_nonneg (pow_nonneg hR.le _) (hW n)
    have hhalf (i : Fin n) :
        (R/4)^(n-(i : ℕ)) * R^(i : ℕ) * W n =
          R^n * W n * (1/4 : ℝ)^(n-(i : ℕ)) := by
      rw [show R/4 = R*(1/4) by ring, mul_pow]
      calc
        _ = (R^(n-(i : ℕ)) * R^(i : ℕ)) * W n * (1/4 : ℝ)^(n-(i : ℕ)) := by ring
        _ = _ := by rw [← pow_add, Nat.sub_add_cancel i.isLt.le]
    let x (i : Fin n) := PowerSeries.coeff (n-(i : ℕ)) a * (jetLift q a b c i).2
    let y (i : Fin n) := PowerSeries.coeff (n-(i : ℕ)) b * q^(i : ℕ) * (jetLift q a b c i).1
    let z (i : Fin n) :=
      (PowerSeries.coeff (n-(i : ℕ)) c * q^(i : ℕ) * (jetLift q a b c i).1) / (1-q^n)
    have xbound (i : Fin n) : |x i| ≤ (R^n * W n) * (1/4 : ℝ)^(n-(i : ℕ)) := by
      dsimp [x]
      rw [abs_mul, ← hhalf]
      have h := (ih i i.isLt).2
      calc
        _ ≤ (R/4)^(n-(i : ℕ)) * (R^(i : ℕ)*W i) :=
          mul_le_mul (ha _ (Nat.sub_pos_of_lt i.isLt)) h (abs_nonneg _) (by positivity)
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hmono i.isLt.le) (pow_nonneg hR.le _)) (by positivity)
    have ybound (i : Fin n) : |y i| ≤ (R^n * W n) * (1/4 : ℝ)^(n-(i : ℕ)) := by
      dsimp [y]
      by_cases hi : D ≤ n-(i : ℕ)
      · rw [abs_mul, abs_mul, abs_pow, ← hhalf]
        calc
          _ ≤ (R/4)^(n-(i : ℕ)) * |q|^(i : ℕ) * (R^(i : ℕ) * W i) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hb _ (Nat.sub_pos_of_lt i.isLt))
              (pow_nonneg (abs_nonneg q) _)) (ih i i.isLt).1 (abs_nonneg _) (by positivity)
          _ = (R/4)^(n-(i : ℕ)) * R^(i : ℕ) * (|q|^(i : ℕ) * W i) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hscale n i hi) (by positivity)
      · rw [hb₀ _ (lt_of_not_ge hi), zero_mul, zero_mul, abs_zero]
        positivity
    have zbound (i : Fin n) : |z i| ≤ (R^n * W n) * (1/4 : ℝ)^(n-(i : ℕ)) := by
      dsimp [z]
      rw [abs_div, abs_mul, abs_mul, abs_pow, ← hhalf]
      calc
        _ = (|PowerSeries.coeff (n-(i : ℕ)) c| * (|q|^(i : ℕ) / |1-q^n|)) *
            |(jetLift q a b c i).1| := by ring
        _ ≤ (R/4)^(n-(i : ℕ)) * (R^(i : ℕ)*W i) :=
          mul_le_mul
            ((mul_le_mul_of_nonneg_left (hsmall n i) (abs_nonneg _)).trans
              (hc _ (Nat.sub_pos_of_lt i.isLt)))
            (ih i i.isLt).1 (abs_nonneg _) (by positivity)
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hmono i.isLt.le) (pow_nonneg hR.le _)) (by positivity)
    have hx := jet_abs_sum_quarter hT x xbound
    have hy := jet_abs_sum_quarter hT y ybound
    have hz := jet_abs_sum_quarter hT z zbound
    rw [jetLift_step q a b c hn]
    constructor
    · change |(∑ i, x i) + (∑ i, y i)| ≤ _
      have h := abs_add_le (∑ i, x i) (∑ i, y i)
      linarith only [h, hx, hy, hT]
    · rw [neg_div, abs_neg]
      change |(∑ i : Fin n, PowerSeries.coeff (n-(i : ℕ)) c * q^(i : ℕ) *
        (jetLift q a b c i).1) / (1-q^n)| ≤ _
      rw [div_eq_mul_inv, Finset.sum_mul]
      simpa only [z, div_eq_mul_inv] using hz.trans (show (R^n * W n)/3 ≤ R^n * W n from by linarith)

end Thin
