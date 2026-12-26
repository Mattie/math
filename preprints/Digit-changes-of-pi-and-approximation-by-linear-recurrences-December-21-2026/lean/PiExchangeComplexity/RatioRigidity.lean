/- Modified from Mick Darling, PiExchangeComplexity ebcafabf (Apache-2.0).
Compare every later degree weight with each earlier jet cost. -/
import PiExchangeComplexity.RankBudget
import PiExchangeComplexity.Margins
import OAI.NumberTheory.PiExponent.Approximation.AdmissibleParameters

namespace PiExchange
open OAI PiExponent PiExponentApprox Real

theorem mult_eq (a : ℕ) : interpolationSeparationConstant (dim a) (sig a) = mult (dim a) := by
  unfold interpolationSeparationConstant mult sig
  push_cast
  rw [div_div_eq_mul_div, div_one]

theorem ratioData (a : ℕ) (x : ℕ → ℝ) (w v θ : ℝ)
    (hv : 0 < v) (hv' : v ≤ 2 * (W a : ℝ)^200)
    (ht : 1/2 < θ) (hx : ∀ j, 1 ≤ x j)
    (lo : ∀ i : Fin (dim a), (D a : ℝ) < x (i.val + 1))
    (sep : ∀ j i : Fin (dim a), j < i → (D a : ℝ)*x (j.val+1) < x (i.val+1)) :
    RankSeparation (fun i : Fin (dim a + 1) => geometricDegreeWeight w x i.val)
      (fun i => geometricJetWeight v θ x i.val) (rankScale (dim a) (sig a)) := by
  have xp (i : ℕ) : 0 < x i := zero_lt_one.trans_le (hx i)
  have tp : 0 < θ := by linarith
  have rp : 0 < rankScale (dim a) (sig a) := by
    have hs := (sigma_margins a).1
    unfold rankScale
    positivity
  refine ⟨rp, ?_, ?_⟩
  · intro i
    unfold geometricJetWeight
    split
    · exact hv
    · exact div_pos (xp _) tp
  · intro j i ji
    cases i using Fin.cases with
    | zero => exact (not_lt_of_ge (Fin.zero_le j) ji).elim
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        simp only [geometricDegreeWeight, geometricJetWeight, Fin.val_zero, Fin.val_succ,
          ite_true, Nat.succ_ne_zero, ite_false]
        exact lt_of_le_of_lt (zeroth_budget a v hv.le hv') (lo i)
      | succ j =>
        simp only [geometricDegreeWeight, geometricJetWeight, Fin.val_succ, Nat.succ_ne_zero, ite_false]
        have hw : (64:ℝ) ≤ W a := by exact_mod_cast W64 a
        have h2 : rankScale (dim a) (sig a) * 2 ≤ D a :=
          zeroth_budget a 2 (by norm_num) (by
            linarith [one_le_pow₀ (n := 200) (show (1:ℝ) ≤ W a by linarith)])
        refine lt_of_le_of_lt ?_ (sep j i (Fin.succ_lt_succ_iff.mp ji))
        calc
          _ ≤ rankScale (dim a) (sig a) * (2 * x (j.val+1)) := by
            apply mul_le_mul_of_nonneg_left _ rp.le
            exact (div_le_iff₀ tp).mpr (by nlinarith [xp (j.val+1)])
          _ ≤ _ := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right h2 (xp _).le

theorem weightBudget (a : ℕ) (ν θ Λ : ℝ) (K : ℕ) (ws : ℝ) (x : ℕ → ℝ)
    (hν : ν ≤ 3) (hθ : θ < 1) (hΛ : 0 < Λ) (hΛ' : Λ ≤ 6)
    (hK : 1 ≤ K) (hl : log K ≤ dim a)
    (hw : (D a : ℝ) < ws) (hx : ∀ i : Fin (dim a), ws ≤ x (i.val + 1)) :
    Λ * (∑ i : Fin (dim a), 1 / x (i.val + 1)) +
      weightErrorCoefficient ν θ K / ws < t a ^ 2 / 3 := by
  have hk : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hw0 : (64:ℝ) ≤ W a := by exact_mod_cast W64 a
  have hw1 : (W a:ℝ)^10 < ws := lt_trans (by exact_mod_cast (D_large a).1) hw
  have hp : 0 < ws := lt_trans (by positivity) hw1
  have he : weightErrorCoefficient ν θ K ≤ 14+2*(dim a:ℝ) := by
    have log4 := Real.log_le_log (by norm_num : (0:ℝ) < 4)
      (by norm_num : (4:ℝ) ≤ 2^2)
    have log200 := Real.log_le_log (by norm_num : (0:ℝ) < 200)
      (by norm_num : (200:ℝ) ≤ 2^8)
    rw [Real.log_pow] at log4 log200
    norm_num at log4 log200
    unfold weightErrorCoefficient
    rw [Real.log_mul (by norm_num) hk.ne', Real.log_mul (by norm_num) hk.ne']
    linarith [log_two_lt_d9]
  have coarse : 14+2*(dim a:ℝ) ≤ 210+2*(dim a:ℝ) := by linarith
  have hs : (∑ i : Fin (dim a), 1 / x (i.val+1)) ≤ (dim a:ℝ)*(1/ws) := by
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun (i : Fin (dim a)) _ => one_div_le_one_div_of_le hp (hx i))
  refine lt_of_le_of_lt ?_ (reserves a).2.2.2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le (by positivity) hw1.le) (by positivity))
  rw [div_eq_mul_one_div (weightErrorCoefficient ..)]
  linarith [mul_le_mul_of_nonneg_right (he.trans coarse) (show 0 ≤ 1/ws by positivity),
    mul_le_mul_of_nonneg_left hs hΛ.le, mul_le_mul_of_nonneg_right hΛ'
      (show 0 ≤ (dim a:ℝ)*(1/ws) by positivity)]

end PiExchange
