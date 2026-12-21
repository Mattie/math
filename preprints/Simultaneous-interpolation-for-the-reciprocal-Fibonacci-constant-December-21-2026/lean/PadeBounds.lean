module

public import PadeRows

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass Finset
open scoped goldenRatio
namespace FibFrame.Gates
open Packed
open FibonacciSpacing FibonacciPrimary
variable {n J N k : ℕ}

open scoped PowerSeries

def PadeBound (C : ℝ) (p : ℕ) (q : ℝ[X]) : Prop :=
  q.coeff 0 = 1 ∧ q.natDegree ≤ 578*p ∧
    (∀ i, |q.coeff i| ≤ Real.exp (C*((p:ℝ)+1))) ∧
    ∀ i > 578*p,
      |PowerSeries.coeff i ((q : ℝ⟦X⟧)*PowerSeries.map goldenEmbPlus plusJet)| ≤
        Real.exp (C*((i:ℝ)+p+1)-389*jetPhiLog*(p:ℝ)*((p:ℝ)-1))

theorem conv_uniform : ∃ R : ℝ, 0 ≤ R ∧ ∀ k l : ℕ, ∀ r : Bool,
    ‖cEntry k r l‖ ≤ Real.exp (R*(k:ℝ)) := by
  obtain ⟨R,hR,h⟩ := plusJet_geometric
  refine ⟨R,hR.le,?_⟩
  intro k l r
  have hp : 1 ≤ Real.exp (R*k) := Real.one_le_exp (by positivity)
  cases r
  · simp only [cEntry,flatJet,ite_false,Bool.false_eq_true]
    split <;> simp [hp,(Real.exp_pos _).le]
  · rw [← cSeries_coeff,Complex.norm_real,Real.norm_eq_abs,cSeries,ite_eq_left rfl,PowerSeries.coeff_X_pow_mul']
    split
    · apply (h _).trans
      rw [← Real.exp_log hR,← Real.exp_natCast_mul,Real.exp_log hR,Real.exp_le_exp]
      have he : ((k-l:ℕ):ℝ) ≤ k := by exact_mod_cast Nat.sub_le k l
      have hlog : Real.log R ≤ R := (Real.log_le_sub_one_of_pos hR).trans (by linarith)
      rw [mul_comm R]
      exact (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right he hR.le)
    · simpa using (Real.exp_pos (R*k)).le

theorem level_le (t : Taylor n) : padeLevel n t.val ≤ n :=
  (Nat.div_le_self ..).trans ((Nat.sub_le ..).trans (t.isLt.le.trans (jetLength_le n)))

theorem simple_mix {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hr : ∀ k l : ℕ, ∀ r, ‖cEntry k r l‖ ≤ Real.exp (R*k))
    (hn : 0 < n) (Q : Denominators n) (t : Taylor n) (hq : PadeBound C (padeLevel n t.val) (Q t))
    (r : Bool) (l : ℕ) :
    ‖mixedEntry Q t r l‖ ≤ Real.exp ((3*C+R+1)*n) := by
  have hu : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (padeLevel n t.val:ℝ) ≤ n := by exact_mod_cast level_le t
  calc
    _ ≤ ∑ _k : Taylor n, Real.exp (2*C*n+R*n) := by
      refine norm_sum_le_of_le _ fun k _ => ?_
      rw [norm_mul,Real.exp_add]
      apply mul_le_mul _ _ (norm_nonneg _) (Real.exp_pos _).le
      · rw [lowerMix,Matrix.of_apply]
        split
        · rw [Complex.norm_real,Real.norm_eq_abs]
          apply (hq.2.2.1 _).trans (Real.exp_le_exp.mpr ?_)
          linarith [mul_le_mul_of_nonneg_left (add_le_add hp hu) hC]
        · simpa using (Real.exp_pos (2*C*n)).le
      · exact (hr _ _ _).trans (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (by exact_mod_cast (k.isLt.le.trans (jetLength_le n))) hR))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
      have hj : (jetLength n:ℝ) ≤ Real.exp n :=
        (show (jetLength n:ℝ) ≤ n from by exact_mod_cast jetLength_le n).trans
          (by linarith [Real.add_one_le_exp (n:ℝ)])
      apply (mul_le_mul_of_nonneg_right hj (Real.exp_pos _).le).trans
      rw [← Real.exp_add,Real.exp_le_exp]
      nlinarith

theorem high_mix {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hn : 0 < n) (Q : Denominators n) (t : Taylor n) (hq : PadeBound C (padeLevel n t.val) (Q t))
    (q : Col n) (hj : hiStart n ≤ exponent q) (ht : tailStart n ≤ t.val) :
    ‖mixedEntry Q t (side q) (topDeg n - exponent q)‖ ≤
    Real.exp ((3*C+R+1)*n - jetPhiLog * tailGain n t.val (exponent q)) := by
  let l := topDeg n - exponent q
  have hl : l < tailStart n := by
    have hj' : exponent q ≤ topDeg n := Nat.le_of_lt_succ (exponent_lt q)
    unfold l tailStart
    omega
  have hlt := hl.le.trans ht
  have hd : 578 * padeLevel n t.val < t.val-l := by
    unfold padeLevel
    have ha := Nat.mul_div_le (t.val-tailStart n) 578
    omega
  rw [tailGain,ite_eq_left hj]
  cases side q
  · rw [mixed_left _ _ _ hlt,coeff_eq_zero_of_natDegree_lt (hq.2.1.trans_lt hd)]
    simpa using (Real.exp_pos _).le
  · rw [mixed_right _ _ _ hlt,Complex.norm_real,Real.norm_eq_abs]
    apply (hq.2.2.2 _ hd).trans (Real.exp_le_exp.mpr ?_)
    have hu : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hp : (padeLevel n t.val:ℝ) ≤ n := by exact_mod_cast level_le t
    have hv : ((t.val-l:ℕ):ℝ) ≤ n := by
      exact_mod_cast (Nat.sub_le t.val l).trans (t.isLt.le.trans (jetLength_le n))
    linarith only [mul_le_mul_of_nonneg_left (add_le_add (add_le_add hv hp) hu) hC,
      mul_nonneg hR (Nat.cast_nonneg n),Nat.cast_nonneg (α:=ℝ) n]

theorem mixed_estimate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∃ Q : Denominators n,
      (∀ t, (Q t).coeff 0 = 1) ∧
      ∀ t : Taylor n, ∀ q : Col n, ‖mixedEntry Q t (side q) (topDeg n-exponent q)‖ ≤
        Real.exp (C*n - jetPhiLog * tailGain n t.val (exponent q)) := by
  obtain ⟨C,hC,h⟩ := plusJet_pade
  obtain ⟨R,hR,hr⟩ := conv_uniform
  refine ⟨3*C+R+1,by positivity,?_⟩
  intro n hn
  choose Q hQ using (fun t : Taylor n => h (padeLevel n t.val))
  refine ⟨Q,fun t => (hQ t).1,?_⟩
  intro t q
  have he := simple_mix hC hR hr hn Q t (hQ t) (side q) (topDeg n-exponent q)
  by_cases hj : hiStart n ≤ exponent q
  · by_cases ht : tailStart n ≤ t.val
    · exact high_mix hC hR hn Q t (hQ t) q hj ht
    · simpa [tailGain,padeLevel,Nat.sub_eq_zero_of_le (lt_of_not_ge ht).le] using he
  · simpa [tailGain,hj] using he

end FibFrame.Gates
