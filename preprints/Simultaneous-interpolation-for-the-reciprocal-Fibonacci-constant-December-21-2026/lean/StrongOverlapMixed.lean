module

public import StrongOverlapEntire
public import PadeBounds

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Polynomial Finset Thin Packed
open scoped PowerSeries goldenRatio
variable {n : ℕ}

def entireRowCoeff (B C : ℝ⟦X⟧) (t : ℕ) (right : Bool) (l : ℕ) : ℂ :=
  if l ≤ t then ((PowerSeries.coeff (t-l) (if right then C else B):ℝ):ℂ) else 0

theorem entireRowCoeff_bound (A : ℝ) (B C : ℝ⟦X⟧)
    (h : ∀ i, ‖PowerSeries.coeff i B‖ ≤ overlapGaussian jetPhiLog A 578 i ∧
        ‖PowerSeries.coeff i C‖ ≤ overlapGaussian jetPhiLog A 578 i) :
    ∀ t l r, ‖entireRowCoeff B C t r l‖ ≤ overlapGaussian jetPhiLog A 578 (t-l) := by
  intro t l r
  by_cases hl : l ≤ t
  · cases r
    · simpa [entireRowCoeff,hl] using (h (t-l)).1
    · simpa [entireRowCoeff,hl] using (h (t-l)).2
  · simp only [entireRowCoeff,ite_eq_right hl,norm_zero,overlapGaussian]; positivity

def entireDenominators (n : ℕ) (B : ℝ⟦X⟧) : Denominators n :=
  fun _ => PowerSeries.trunc (jetLength n) B

theorem entireDenominators_const {B : ℝ⟦X⟧} (hB : PowerSeries.coeff 0 B = 1)
    (t : Taylor n) : ((entireDenominators n B) t).coeff 0 = 1 := by
  rw [entireDenominators,PowerSeries.coeff_trunc,ite_eq_left (Nat.zero_le _ |>.trans_lt t.isLt),hB]

theorem coeff_mul_trunc_left {B W : ℝ⟦X⟧} {i J : ℕ} (hi : i < J) :
    PowerSeries.coeff i ((PowerSeries.trunc J B : ℝ⟦X⟧)*W) = PowerSeries.coeff i (B*W) := by
  simp only [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro k hk
  have h₁ : k < J := (Nat.le_of_lt_succ (mem_range.mp hk)).trans_lt hi
  rw [PowerSeries.coeff_coe_trunc_of_lt h₁]
theorem entire_mixedEntry (B C : ℝ⟦X⟧)
    (hC : C = PowerSeries.map goldenEmbPlus plusJet*B) (t : Taylor n) (r : Bool) (l : ℕ) :
    mixedEntry (entireDenominators n B) t r l = entireRowCoeff B C t r l := by
  by_cases h : l ≤ t.val
  · cases r
    · rw [mixed_left _ _ _ h,entireRowCoeff,ite_eq_left h,entireDenominators,
        PowerSeries.coeff_trunc,ite_eq_left ((Nat.sub_le _ _).trans_lt t.isLt)]
      rfl
    · rw [mixed_right _ _ _ h,entireRowCoeff,ite_eq_left h,entireDenominators,
        coeff_mul_trunc_left ((Nat.sub_le _ _).trans_lt t.isLt)]
      simp only [ite_true,hC,mul_comm]
  · rw [entireRowCoeff,ite_eq_right h,mixed_series,cSeries]
    cases r
    · simp [h,PowerSeries.coeff_X_pow_mul']
    · simp [h,PowerSeries.coeff_X_pow_mul',mul_assoc]

def entireTailGain (n t j : ℕ) : ℝ :=
  if hiStart n ≤ j then ((t-(topDeg n-j):ℕ):ℝ)^2/578 else 0

theorem entire_mixed_estimate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∃ Q : Denominators n,
      (∀ t, (Q t).coeff 0 = 1) ∧
      ∀ t : Taylor n, ∀ q : Col n, ‖mixedEntry Q t (side q) (topDeg n-exponent q)‖ ≤
        Real.exp (C*n - jetPhiLog * entireTailGain n t.val (exponent q)) := by
  obtain ⟨A,B,C,hA,hB,hC,hG⟩ := plusJet_entire_overlap
  refine ⟨A,hA,fun n hn => ⟨entireDenominators n B,fun t => entireDenominators_const hB t,?_⟩⟩
  intro t q
  let l := topDeg n-exponent q
  have hG' := entireRowCoeff_bound A B C (by simpa only [jetPhiLog] using hG) t.val l (side q)
  rw [entire_mixedEntry B C hC]
  apply hG'.trans
  unfold overlapGaussian
  apply Real.exp_le_exp.mpr
  have htn : (t.val:ℝ) ≤ n := by exact_mod_cast t.isLt.le.trans (jetLength_le n)
  have hL : ((t.val-l:ℕ):ℝ) ≤ n := (Nat.cast_le.mpr (Nat.sub_le ..)).trans htn
  have hlin := mul_le_mul_of_nonneg_left hL hA
  have hTail : entireTailGain n t.val (exponent q) ≤ ((t.val-l:ℕ):ℝ)^2/578 := by
    unfold entireTailGain
    split_ifs
    · exact le_rfl
    · positivity
  have htail := mul_le_mul_of_nonneg_left hTail jetPhiLog_pos.le
  linarith only [hlin,htail]

end FibFrame.Gates
