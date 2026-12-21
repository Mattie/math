module

public import JetFibonacciPrefix

@[expose] public section

open Polynomial Finset
open scoped PowerSeries BigOperators

namespace Thin

theorem jetCut_square_bound {D : ℕ} (hD : 0 < D) {s : ℝ} (hs : 0 ≤ s)
    {k i : ℕ} (hi : min k (jetCut D s 0) ≤ i) (hi' : i ≤ max k (jetCut D s 0)) :
    (i:ℝ)^2/(D:ℝ)-s*i ≤ (k:ℝ)^2/(D:ℝ)-s*k+1/(D:ℝ) := by
  let m := jetCut D s 0
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  obtain ⟨hm₀,hm₁⟩ := jetCut_bounds D (s := s) (i := 0) (by simpa using hs)
  simp only [Nat.cast_zero,mul_zero,sub_zero] at hm₀ hm₁
  have he (j : ℕ) : (j:ℝ)^2/(D:ℝ)-s*j =
      ((j:ℝ)-(D:ℝ)*s/2)^2/(D:ℝ)-(D:ℝ)*s^2/4 := by
    field_simp
    ring
  rw [he i, he k]
  have hsq : ((i:ℝ)-(D:ℝ)*s/2)^2 ≤ ((k:ℝ)-(D:ℝ)*s/2)^2+1 := by
    by_cases hk : k ≤ m
    · have hik : (k:ℝ) ≤ i := by exact_mod_cast (show k ≤ i by simpa only [m,min_eq_left hk] using hi)
      have him : (i:ℝ) ≤ m := by exact_mod_cast (show i ≤ m by simpa only [m,max_eq_right hk] using hi')
      nlinarith only [mul_nonneg (sub_nonneg.mpr hik)
        (show 0 ≤ (D:ℝ)*s-(i:ℝ)-k by dsimp only [m] at him; linarith)]
    · have hk' : m ≤ k := Nat.le_of_not_ge hk
      have hik : (i:ℝ) ≤ k := by exact_mod_cast (show i ≤ k by simpa only [m,max_eq_left hk'] using hi')
      have him : m ≤ i := by simpa only [m,min_eq_right hk'] using hi
      by_cases him' : m = i
      · subst i
        have h₁ : 0 ≤ (D:ℝ)*s/2-(m:ℝ) := by dsimp only [m]; linarith
        have h₂ : (D:ℝ)*s/2-(m:ℝ) ≤ 1 := by dsimp only [m]; linarith
        have := pow_le_one₀ h₁ h₂ (n := 2)
        nlinarith only [this,sq_nonneg ((k:ℝ)-(D:ℝ)*s/2)]
      · have hh : (m:ℝ)+1 ≤ i := by exact_mod_cast (Nat.succ_le_of_lt (lt_of_le_of_ne him him'))
        have hsum : (D:ℝ)*s ≤ (i:ℝ)+k := by dsimp only [m] at hh; linarith
        nlinarith only [mul_nonneg (sub_nonneg.mpr hik) (sub_nonneg.mpr hsum)]
  have := div_le_div_of_nonneg_right hsq hD'.le
  rw [add_div] at this
  linarith

variable {K : Type*} [NormedField K]

theorem jet_trunc_difference_eval (w : K⟦X⟧) {D : ℕ} {k L : ℕ} {s κ R : ℝ} {x : K}
    (hD : 0 < D) (hs : 0 ≤ s) (hκ : 0 ≤ κ) (hR : 1 ≤ R)
    (hx : ‖x‖ ≤ Real.exp (-κ*s))
    (hL : max k (jetCut D s 0) ≤ L)
    (hw : ∀ i, ‖PowerSeries.coeff i w‖ ≤ R^i*jetQuadraticWeight (Real.exp κ) D i) :
    ‖(w.trunc (jetCut D s 0)).eval x-(w.trunc k).eval x‖ ≤
      ((L:ℝ)+1)*R^L*Real.exp (κ*((k:ℝ)^2/(D:ℝ)-s*k+1/(D:ℝ))) := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  let m := jetCut D s 0
  let p := w.trunc m-w.trunc k
  have hpdeg {i : ℕ} : (w.trunc i).natDegree ≤ i :=
    natDegree_le_iff_degree_le.mpr (PowerSeries.degree_trunc_lt w i).le
  have hp : p.natDegree ≤ max m k := natDegree_sub_le_of_le hpdeg hpdeg
  have hp' : p.natDegree ≤ L := hp.trans (by simpa only [max_comm,m] using hL)
  let E := Real.exp (κ*((k:ℝ)^2/(D:ℝ)-s*k+1/(D:ℝ)))
  change ‖(w.trunc m).eval x-(w.trunc k).eval x‖ ≤ _
  rw [← eval_sub]
  change ‖p.eval x‖ ≤ _
  rw [Polynomial.eval_eq_sum_range]
  refine (norm_sum_le _ _).trans ?_
  have hterm (i : ℕ) (hi : i ∈ Finset.range (p.natDegree+1)) :
      ‖p.coeff i*x^i‖ ≤ R^L*E := by
    have hip := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hiL := hip.trans hp'
    have hmax : i ≤ max k m := hip.trans (by simpa only [max_comm] using hp)
    have hbound (hmin : min k m ≤ i) : ‖PowerSeries.coeff i w*x^i‖ ≤ R^L*E := by
      have hxpow : ‖x‖^i ≤ Real.exp (-κ*s*(i:ℝ)) := by
        rw [mul_comm, Real.exp_natCast_mul]
        exact pow_le_pow_left₀ (norm_nonneg _) hx _
      rw [norm_mul,norm_pow]
      have hwgt : 0 ≤ jetQuadraticWeight (Real.exp κ) D i := by
        unfold jetQuadraticWeight
        positivity
      refine (mul_le_mul (hw i) hxpow (pow_nonneg (norm_nonneg _) _) (mul_nonneg (pow_nonneg hR0 _) hwgt)).trans ?_
      rw [mul_assoc]
      apply mul_le_mul (pow_le_pow_right₀ hR hiL) _ (mul_nonneg hwgt (Real.exp_pos _).le) (pow_nonneg hR0 _)
      rw [jetQuadraticWeight, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have ht := mul_le_mul_of_nonneg_left (jetCut_square_bound hD hs hmin hmax) hκ
      linarith only [ht]
    by_cases hm : i < m <;> by_cases hk : i < k
    · simp only [p,coeff_sub,PowerSeries.coeff_trunc,ite_eq_left hm,ite_eq_left hk,sub_self,zero_mul,norm_zero]
      positivity
    · simpa only [p,coeff_sub,PowerSeries.coeff_trunc,ite_eq_left hm,ite_eq_right hk,sub_zero] using hbound ((min_le_left k m).trans (Nat.le_of_not_gt hk))
    · simpa only [p,coeff_sub,PowerSeries.coeff_trunc,ite_eq_right hm,ite_eq_left hk,zero_sub,neg_mul,norm_neg] using hbound ((min_le_right k m).trans (Nat.le_of_not_gt hm))
    · simp only [p,coeff_sub,PowerSeries.coeff_trunc,ite_eq_right hm,ite_eq_right hk,sub_self,zero_mul,norm_zero]
      positivity
  refine (sum_le_sum hterm).trans ?_
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add,Nat.cast_one]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr hp') 1) (by positivity)

end Thin
