module

public import StrongOverlapColumns
public import StrongOverlapNegative

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Finset Filter Topology

def omittedLeftDebit {n : ℕ} (z : Pick n) (t : ℕ) : ℝ := by
  classical
  exact if t ∈ unusedDepths z false then overlapHoleWeight n t else 0

theorem strong_taylor_selected :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n > 0, ∀ (z : Pick n) (t : Fin (jetLength n)),
      let col := z (negRow (.inr t))
      let q := exponent col
      ‖divergentEntry t.val (side col) q‖ ≤ Real.exp (C*n+jetPhiLog*
        (fee n t+rightTax n col-strongHighGain n n q-omittedLeftDebit z t)) := by
  classical
  obtain ⟨C₀,hC₀,H₀⟩ := strong_divergent_taylor_entries
  obtain ⟨C₁,hC₁,H₁⟩ := negative_coefficient_quadratic
  let C := max C₀ C₁
  have hC : 0 ≤ C := hC₀.trans (le_max_left ..)
  refine ⟨C,hC,?_⟩
  intro n hn z t col q
  by_cases ht : t.val ∈ unusedDepths z false
  · have htB := overlap_low_level (mem_unusedDepths.mp ht).1
    have hin := unused_left_diag z ht
    change ¬ (side col = false ∧ q = t.val) at hin
    by_cases hside : side col = false
    · have hqt : t.val ≠ q := fun h => hin ⟨hside,h.symm⟩
      rw [hside]
      simp only [divergentEntry,Bool.false_eq_true,ite_false,ite_eq_right hqt,norm_zero]
      positivity
    · have hside' : side col = true := Bool.eq_true_of_not_eq_false hside
      by_cases hqt : q ≤ t.val
      · rw [hside']
        simp only [divergentEntry,ite_true,ite_eq_left hqt]
        have hbound := overlap_left_unused hqt htB (overlap_bLevel_bound hn)
        have hfees : fee n t = 0 := by
          unfold fee
          apply sum_eq_zero
          intro y _
          have h := iLevel_mono n (Nat.zero_le y)
          rw [iLevel_zero] at h
          exact max_eq_left (sub_nonpos.mpr (htB.trans h))
        have hgain : strongHighGain n n q = 0 := by
          unfold strongHighGain
          apply sum_eq_zero
          intro y _
          have h := iLevel_mono n (Nat.zero_le y)
          rw [iLevel_zero] at h
          exact ramp_of_nonpos (sub_nonpos.mpr ((Nat.cast_le.mpr hqt).trans (htB.trans h)))
        rw [hfees,hgain]
        simp only [rightTax,hside',q,ite_true,omittedLeftDebit,ite_eq_left ht,overlapHoleWeight]
        have hh := H₁ (t.val-q)
        rw [Nat.cast_sub hqt] at hh
        refine hh.trans (Real.exp_le_exp.mpr ?_)
        have ht' : (t.val:ℝ) ≤ n := by exact_mod_cast t.isLt.le.trans (jetLength_le n)
        have hc := mul_le_mul_of_nonneg_right (le_max_right C₀ C₁) (Nat.cast_nonneg (α:=ℝ) n)
        have hA := mul_le_mul_of_nonneg_right
          (show (t.val:ℝ)-q ≤ n by linarith [Nat.cast_nonneg (α:=ℝ) q]) hC₁
        have hB := mul_le_mul_of_nonneg_left hbound jetPhiLog_pos.le
        dsimp only [C] at *
        nlinarith only [hA,hB,hc]
      · rw [hside']
        simp only [divergentEntry,ite_true,ite_eq_right hqt,norm_zero]
        positivity
  · have h0 := H₀ n (side col) q t t.isLt
    simp only [omittedLeftDebit,ite_eq_right ht,sub_zero,rightTax,q] at *
    exact h0.trans (Real.exp_le_exp.mpr (add_le_add_left
      (mul_le_mul_of_nonneg_right (le_max_left C₀ C₁) (Nat.cast_nonneg n)) _))

end FibFrame.Gates
