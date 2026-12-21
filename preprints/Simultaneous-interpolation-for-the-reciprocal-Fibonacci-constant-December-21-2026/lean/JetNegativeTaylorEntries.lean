module

public import JetNegative
public import JetNegativeLevels

@[expose] public section

open Finset
open scoped PowerSeries goldenRatio

namespace FibFrame.Gates

open Packed Thin

theorem highGain_le_fee {n j t : ℕ} (hjt : j ≤ t) : highGain n n j ≤ fee n t := by
  unfold highGain fee iLevel
  apply sum_le_sum
  intro y _
  apply max_le_max le_rfl
  have hB := bLevel_le_zero n y
  have hjt' : (j:ℝ) ≤ t := by exact_mod_cast hjt
  linarith

theorem negative_coefficient_quadratic :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      ‖plusComplex (PowerSeries.coeff k minusJet)‖ ≤
        Real.exp (C*k+jetPhiLog*(k:ℝ)^2/389) := by
  obtain ⟨R,hR,h⟩ := minusJet_other_quadratic
  let R' := max 1 R
  have hRR' : R ≤ R' := le_max_right ..
  have hR' : 1 ≤ R' := le_max_left ..
  have hR'0 : 0 < R' := zero_lt_one.trans_le hR'
  refine ⟨Real.log R',Real.log_nonneg hR',fun k => ?_⟩
  have h' : ‖plusComplex (PowerSeries.coeff k minusJet)‖ ≤ R^k*jetQuadraticWeight φ 389 k := by
    simpa only [jetComplex_norm,PowerSeries.coeff_map] using h k
  refine h'.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le hRR' _) (by
    unfold jetQuadraticWeight
    positivity)).trans_eq ?_)
  rw [jetQuadraticWeight, Real.rpow_def_of_pos Real.goldenRatio_pos]
  calc
    _ = Real.exp ((k:ℝ)*Real.log R'+Real.log φ*((k:ℝ)^2/389)) := by
      rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log hR'0]
      norm_num only [Nat.cast_ofNat]
    _ = _ := by dsimp [jetPhiLog]; congr 1; ring

theorem divergent_taylor_entries :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (right : Bool) (j t : ℕ), t < jetLength n →
      ‖divergentEntry t right j‖ ≤ Real.exp (C*n+jetPhiLog*
        (fee n t+(if right then tax n j else 0)-highGain n n j)) := by
  obtain ⟨C,hC,h⟩ := negative_coefficient_quadratic
  have hκ := jetPhiLog_pos
  refine ⟨C,hC,fun n right j t ht => ?_⟩
  have ht' : (t:ℝ) ≤ n := by exact_mod_cast ht.le.trans (jetLength_le n)
  cases right
  · by_cases he : t = j
    · subst t
      simp only [divergentEntry,Bool.false_eq_true,ite_false,ite_true,norm_one,add_zero]
      apply Real.one_le_exp
      have hh := highGain_le_fee (n := n) (t := j) le_rfl
      exact add_nonneg (by positivity) (mul_nonneg hκ.le (sub_nonneg.mpr hh))
    · simp only [divergentEntry,Bool.false_eq_true,ite_false,ite_eq_right he,norm_zero]
      positivity
  · by_cases hjt : j ≤ t
    · simp only [divergentEntry,ite_true,ite_eq_left hjt]
      refine (h (t-j)).trans (Real.exp_le_exp.mpr ?_)
      have hjt' : (j:ℝ) ≤ t := by exact_mod_cast hjt
      have hh := divergent_level_bound hjt (by nlinarith only [ht',(Nat.cast_nonneg j : 0 ≤ (j:ℝ)),(Nat.cast_nonneg n : 0 ≤ (n:ℝ))] :
        (t:ℝ)-j ≤ (389/2:ℝ)*n)
      rw [Nat.cast_sub hjt]
      have H := mul_le_mul_of_nonneg_left hh hκ.le
      have H' := mul_le_mul_of_nonneg_left (show (t:ℝ)-j ≤ n by linarith only [ht',(Nat.cast_nonneg j : 0 ≤ (j:ℝ))]) hC
      nlinarith only [H,H']
    · simp only [divergentEntry,ite_true,ite_eq_right hjt,norm_zero]
      positivity

end FibFrame.Gates
