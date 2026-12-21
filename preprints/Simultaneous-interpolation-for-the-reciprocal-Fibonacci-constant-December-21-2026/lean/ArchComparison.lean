module

public import ArchShift

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass Finset
open scoped goldenRatio
namespace FibFrame.Gates
open Packed
open FibonacciSpacing FibonacciPrimary
variable {n J N k : ℕ}

theorem reflection_error (hn : 0 < n) (hc : Fintype.card (RootIndex n) ≤ n) :
    (∑ i : RootIndex n, reflectionLog * (height i.1.val.1 i.1.val.2:ℝ)) ≤
      4 * |reflectionLog| * (n:ℝ)^2 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  calc
    _ ≤ ∑ _i : RootIndex n, |reflectionLog| * (4*(n:ℝ)) := by
      refine sum_le_sum fun i _ => mul_le_mul (le_abs_self _) ?_ (Nat.cast_nonneg _) (abs_nonneg _)
      have hh : (height i.1.val.1 i.1.val.2:ℝ) ≤ radial i/2+3 := (gate_height_log_radii _ _).2
      linarith [radial_le_n i]
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      have hc' : (Fintype.card (RootIndex n):ℝ) ≤ n := by exact_mod_cast hc
      convert mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ |reflectionLog| *(4*(n:ℝ))) using 1
      ring

theorem expense_bound {K : ℝ} (hK : 0 ≤ K) (hc : Fintype.card (RootIndex n) ≤ n) :
    16*K*(Fintype.card (RootIndex n):ℝ) +
      K/2*(((band n true).card:ℝ)^2+(negCount n:ℝ)^2) ≤ 17*K*(n:ℝ)^2 := by
  have hb := card_bands n
  have hp : ((band n true).card:ℝ)^2 ≤ (n:ℝ)^2 := by
    exact_mod_cast Nat.pow_le_pow_left (by omega : (band n true).card ≤ n) 2
  have hm : (negCount n:ℝ)^2 ≤ (n:ℝ)^2 := by
    exact_mod_cast Nat.pow_le_pow_left (by unfold negCount;omega : negCount n ≤ n) 2
  have hr : (Fintype.card (RootIndex n):ℝ) ≤ (n:ℝ)^2 := by
    exact_mod_cast hc.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  linarith only [mul_le_mul_of_nonneg_left hp hK,mul_le_mul_of_nonneg_left hm hK,
    mul_le_mul_of_nonneg_left hr hK]

def errorCoeff (K : ℝ) := 4 * |reflectionLog| + 17*K

theorem compare_one_pair {K : ℝ} (hK : 0 ≤ K) (hs : Separated K)
    (hn : 0 < n) (hc : Fintype.card (RootIndex n) ≤ n)
    (u v : ℤ) (p : Pick n) (hp : minors n u v p ≠ 0)
    (δ : ℝ) (hd : ∀ p : Pick n, ‖baseDet n u v p‖ ≤ Real.exp (jetPhiLog*(baseCost n + δ*(n:ℝ)^3))) :
    Real.log (pairSize (minors n u v p)) ≤ Real.log (within n) +
      2*jetPhiLog*(reducedCost n + δ*(n:ℝ)^3) + errorCoeff K*(n:ℝ)^2 := by
  have hpos := pair_pos hp
  have he := mul_le_mul_of_nonneg_right (evaluation_pair hK hs n) hpos.le
  rw [paired_changes,allShift_pair] at he
  have hf := he.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (hd _) (hd _) (norm_nonneg _) (Real.exp_pos _).le) (Real.exp_pos _).le)
  rw [← Real.exp_add,← Real.exp_add] at hf
  have hl := Real.log_le_log (mul_pos (Real.exp_pos _) hpos) hf
  rw [Real.log_mul (Real.exp_pos _).ne' hpos.ne',Real.log_exp,Real.log_exp] at hl
  unfold errorCoeff
  linarith only [hl,reflection_error hn hc,expense_bound hK hc,exact_cancellation n K,within_bound n hK hs]

end FibFrame.Gates
