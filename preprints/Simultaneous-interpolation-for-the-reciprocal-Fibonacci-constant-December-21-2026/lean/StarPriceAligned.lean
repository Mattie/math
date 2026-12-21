module

public import StarPricePositive

@[expose] public section

open Finset
open scoped PowerSeries

namespace FibFrame.Gates

open Thin

noncomputable def starAlignedPiece (J : ℕ) (y A : ℂ) : Piece :=
  ⟨fun _ => 0, fun r l => A*(y^l*(if r then positiveJetValue y else 1)-positivePrefix J y r l)⟩

theorem starAlignedPiece_split (J : ℕ) (y A : ℂ) (r : Bool) (l : ℕ) :
    A*y^l*(if r then positiveJetValue y else 1) =
      freeRow J (fun t => A*y^t) r l + (starAlignedPiece J y A).full J true r l := by
  rw [Piece.full_split,freeRow_smul]
  simp only [starAlignedPiece,zero_mul,sum_const_zero,zero_add]
  ring

theorem starAlignedPiece_zero (J : ℕ) (y A : ℂ) (r : Bool) (l a : ℕ) (ha : a < J) :
    (starAlignedPiece J y A).term J true a r l = 0 := by
  simp [Piece.term,starAlignedPiece,ha.ne]

theorem starAlignedPiece_bound {R : ℝ} {J : ℕ} {y A : ℂ}
    (hR : 1 ≤ R) (h : ∀ i, ‖PowerSeries.coeff i positiveSeries‖ ≤ R^i) (hy : R*‖y‖ ≤ 1/2)
    (r : Bool) (l : ℕ) :
    ‖(starAlignedPiece J y A).term J true J r l‖ ≤ 2*‖A‖*R^J*‖y‖^J := by
  have hR0 := zero_le_one.trans hR
  have hy1 : ‖y‖ ≤ 1 := (le_mul_of_one_le_left (norm_nonneg y) hR).trans (hy.trans (by norm_num))
  simp only [Piece.term,starAlignedPiece,ite_true,norm_mul]
  have hr : ‖y^l*(if r then positiveJetValue y else 1)-positivePrefix J y r l‖ ≤
      2*R^J*‖y‖^J := by
    cases r
    · simp only [positivePrefix_left,Bool.false_eq_true,ite_false,mul_one]
      by_cases hl : l < J
      · rw [ite_eq_left hl,sub_self,norm_zero]
        positivity
      · rw [ite_eq_right hl,sub_zero,norm_pow]
        refine (pow_le_pow_of_le_one (norm_nonneg _) hy1 (Nat.le_of_not_gt hl)).trans ?_
        apply le_mul_of_one_le_left (pow_nonneg (norm_nonneg _) _)
        linarith only [one_le_pow₀ hR (n := J)]
    · simp only [positivePrefix_right,ite_true,← mul_sub,norm_mul,norm_pow]
      have hs := jetEval_sub_trunc_tail (w := positiveSeries) (J-l) hR0 h hy
      refine (mul_le_mul_of_nonneg_left hs (pow_nonneg (norm_nonneg _) _)).trans ?_
      rw [mul_pow]
      have hRL : R^(J-l) ≤ R^J := pow_le_pow_right₀ hR (Nat.sub_le ..)
      have hyl : (‖y‖^l)*(‖y‖^(J-l)) ≤ ‖y‖^J := by
        rw [← pow_add]
        exact pow_le_pow_of_le_one (norm_nonneg _) hy1 (by omega)
      calc
        _ = (2*R^(J-l))*(‖y‖^l*‖y‖^(J-l)) := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hRL (by norm_num))
          hyl (by positivity) (by positivity)
  exact (mul_le_mul_of_nonneg_left hr (norm_nonneg _)).trans_eq (by ring)

end FibFrame.Gates
