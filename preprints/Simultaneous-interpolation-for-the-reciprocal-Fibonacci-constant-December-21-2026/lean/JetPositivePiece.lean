module

public import JetPositiveAlgebra
public import JetForwardResidual

@[expose] public section

open Polynomial Finset
open scoped PowerSeries

namespace FibFrame.Gates

open Thin

theorem positive_trunc_norm {R : ℝ} {y : ℂ} (hR : 1 ≤ R)
    (h : ∀ i, ‖PowerSeries.coeff i positiveSeries‖ ≤ R^i) (hy : R*‖y‖ ≤ 1) (K : ℕ) :
    ‖(positiveSeries.trunc K).eval y‖ ≤ (K:ℝ)+1 := by
  have hd : (positiveSeries.trunc K).natDegree ≤ K :=
    natDegree_le_iff_degree_le.mpr (PowerSeries.degree_trunc_lt _ K).le
  rw [eval_eq_sum_range]
  refine (norm_sum_le _ _).trans ?_
  have hterm (i : ℕ) (_hi : i ∈ range ((positiveSeries.trunc K).natDegree+1)) :
      ‖(positiveSeries.trunc K).coeff i*y^i‖ ≤ 1 := by
    rw [norm_mul,norm_pow,PowerSeries.coeff_trunc]
    split_ifs with hi
    · refine (mul_le_mul_of_nonneg_right (h i) (pow_nonneg (norm_nonneg _) _)).trans ?_
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (zero_le_one.trans hR) (norm_nonneg _)) hy
    · simp only [norm_zero,zero_mul,zero_le_one]
  refine (sum_le_sum hterm).trans ?_
  norm_num
  exact_mod_cast hd

theorem cEntry_norm {R : ℝ} (hR : 1 ≤ R)
    (h : ∀ i, ‖PowerSeries.coeff i positiveSeries‖ ≤ R^i) (t l : ℕ) (r : Bool) :
    ‖cEntry t r l‖ ≤ R^t := by
  cases r
  · simp only [cEntry,flatJet,Bool.false_eq_true,ite_false]
    split_ifs <;> simp only [norm_zero,norm_one]
    · exact one_le_pow₀ hR
    · exact pow_nonneg (zero_le_one.trans hR) _
  · simp only [cEntry,flatJet,ite_true]
    split_ifs
    · exact (h (t-l)).trans (pow_le_pow_right₀ hR (Nat.sub_le t l))
    · simp only [norm_zero]
      exact pow_nonneg (zero_le_one.trans hR) _

theorem qPiece_norm {A R : ℝ} {J : ℕ} {y : ℂ} {u : ℂ × ℂ}
    (hR : 1 ≤ R) (h : ∀ i, ‖PowerSeries.coeff i positiveSeries‖ ≤ R^i) (hy : R*‖y‖ ≤ 1)
    (hu₁ : ‖u.1‖ ≤ A) (hu₂ : ‖u.2‖ ≤ A) (r : Bool) (l a : ℕ) (ha : a ≤ J) :
    ‖(qPiece J y u).term J true a r l‖ ≤ ((J:ℝ)+2)*A*‖y‖^a := by
  have hA := (norm_nonneg u.1).trans hu₁
  have hy1 : ‖y‖ ≤ 1 := (le_mul_of_one_le_left (norm_nonneg y) hR).trans hy
  by_cases haJ : a = J
  · subst a
    simp only [Piece.term,qPiece,ite_true]
    by_cases hl : J ≤ l
    · rw [ite_eq_left hl,norm_mul,norm_pow]
      have hu : ‖component r u‖ ≤ A := by cases r <;> assumption
      refine (mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) hy1 hl) hu (norm_nonneg _) (by positivity)).trans ?_
      have h : A ≤ ((J:ℝ)+2)*A := le_mul_of_one_le_left hA (by linarith only [(Nat.cast_nonneg J : 0 ≤ (J:ℝ))])
      rw [mul_comm (‖y‖^J)]
      exact mul_le_mul_of_nonneg_right h (pow_nonneg (norm_nonneg _) _)
    · rw [ite_eq_right hl,norm_zero]
      positivity
  · simp only [Piece.term,ite_eq_right haJ,qPiece,ite_true,bEntry]
    by_cases he : r = true ∧ a = l
    · rw [ite_eq_left he.1,ite_eq_left he.2,mul_one,norm_mul,norm_pow]
      have htail := positive_trunc_norm hR h hy (J-a)
      have hJL : ((J-a:ℕ):ℝ) ≤ J := Nat.cast_le.mpr (Nat.sub_le _ _)
      have hsub : ‖u.2-u.1*(positiveSeries.trunc (J-a)).eval y‖ ≤ ((J:ℝ)+2)*A := by
        refine (norm_sub_le ..).trans ?_
        rw [norm_mul]
        have H := mul_le_mul hu₁ (htail.trans (add_le_add_left hJL 1))
          (norm_nonneg _) hA
        nlinarith only [H,hu₂]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hsub (pow_nonneg (norm_nonneg _) _)
    · push Not at he
      cases r
      · simp only [Bool.false_eq_true,ite_false,mul_zero,norm_zero]
        positivity
      · simp only [ite_true,ite_eq_right (he rfl),mul_zero,norm_zero]
        positivity

theorem ePiece_norm {R : ℝ} {J : ℕ} {y E : ℂ}
    (hR : 1 ≤ R) (h : ∀ i, ‖PowerSeries.coeff i positiveSeries‖ ≤ R^i) (hy : R*‖y‖ ≤ 1/2)
    (r : Bool) (l a : ℕ) (ha : a ≤ J) :
    ‖(ePiece J y E).term J false a r l‖ ≤ 2*‖E‖*R^(2*J)*‖y‖^(J+a) := by
  have hR0 := zero_le_one.trans hR
  have hy1 : ‖y‖ ≤ 1 := (le_mul_of_one_le_left (norm_nonneg y) hR).trans (hy.trans (by norm_num))
  by_cases haJ : a = J
  · subst a
    simp only [Piece.term,ePiece,ite_true,norm_mul]
    rw [← two_mul]
    have hr : ‖y^l*(if r then positiveJetValue y else 1)-positivePrefix (2*J) y r l‖ ≤
        2*R^(2*J)*‖y‖^(2*J) := by
      cases r
      · simp only [positivePrefix_left,Bool.false_eq_true,ite_false,mul_one]
        by_cases hl : l < 2*J
        · rw [ite_eq_left hl,sub_self,norm_zero]
          positivity
        · rw [ite_eq_right hl,sub_zero,norm_pow]
          refine (pow_le_pow_of_le_one (norm_nonneg _) hy1 (Nat.le_of_not_gt hl)).trans ?_
          apply le_mul_of_one_le_left (pow_nonneg (norm_nonneg _) _)
          linarith only [one_le_pow₀ hR (n := 2*J)]
      · simp only [positivePrefix_right,ite_true,← mul_sub,norm_mul,norm_pow]
        have hs := jetEval_sub_trunc_tail (w := positiveSeries) (2*J-l) hR0 h hy
        refine (mul_le_mul_of_nonneg_left hs (pow_nonneg (norm_nonneg _) _)).trans ?_
        rw [mul_pow]
        have hRL : R^(2*J-l) ≤ R^(2*J) := pow_le_pow_right₀ hR (Nat.sub_le ..)
        have hyl : (‖y‖^l)*(‖y‖^(2*J-l)) ≤ ‖y‖^(2*J) := by
          rw [← pow_add]
          exact pow_le_pow_of_le_one (norm_nonneg _) hy1 (by omega)
        calc
          _ = (2*R^(2*J-l))*(‖y‖^l*‖y‖^(2*J-l)) := by ring
          _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hRL (by norm_num))
            hyl (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_left hr (norm_nonneg _)).trans_eq (by ring)
  · simp only [Piece.term,ite_eq_right haJ,ePiece,Bool.false_eq_true,ite_false,norm_mul,norm_pow]
    have hc := (cEntry_norm hR h (J+a) l r).trans (pow_le_pow_right₀ hR (by omega : J+a ≤ 2*J))
    refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans ?_
    calc
      _ = ‖E‖*R^(2*J)*‖y‖^(J+a) := by ring
      _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg (norm_nonneg E) (pow_nonneg hR0 (2*J))) (pow_nonneg (norm_nonneg y) (J+a))]

end FibFrame.Gates
