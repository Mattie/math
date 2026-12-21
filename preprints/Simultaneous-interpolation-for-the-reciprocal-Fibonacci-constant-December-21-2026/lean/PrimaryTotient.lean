module

public import PrimaryLoss
public import Mathlib.NumberTheory.ArithmeticFunction.Totient

@[expose] public section

noncomputable section
namespace FibonacciPrimary
open Finset Filter Topology MeasureScout MeasureScout.Density ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

def fibLog : ArithmeticFunction ℝ :=
  ⟨fun d => lg (Nat.fib d), by simp [lg]⟩

def stepLog : ArithmeticFunction ℝ :=
  ⟨atom, by simp [atom, step, pre, lg]⟩

theorem fibLog_eq : fibLog = stepLog * (ζ : ArithmeticFunction ℕ) := by
  ext n
  by_cases hn : n = 0
  · simp [hn]
  rw [coe_mul_zeta_apply]
  change lg (Nat.fib n) = ∑ d ∈ n.divisors, atom d
  rw [fib_reconstruction n (Nat.pos_of_ne_zero hn)]
  unfold atom lg
  push_cast
  rw [Real.log_prod, sum_div]
  intro d hd
  exact_mod_cast (step_pos (Nat.pos_of_mem_divisors hd)).ne'

theorem stepLog_eq : stepLog = fibLog * (μ : ArithmeticFunction ℤ) := by
  rw [fibLog_eq, mul_assoc, coe_zeta_mul_coe_moebius, mul_one]

theorem atom_totient_error (n : ℕ) :
    |atom n - (n.totient:ℝ)| ≤ 2 * (#n.divisors : ℝ) := by
  change |stepLog n - ((totient : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) n| ≤ _
  rw [stepLog_eq, ← coe_id_mul_coe_moebius ℝ, ArithmeticFunction.mul_apply,
    ArithmeticFunction.mul_apply, ← sum_sub_distrib]
  simp_rw [← sub_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ x ∈ n.divisorsAntidiagonal, (2:ℝ) := by
      apply sum_le_sum
      intro x hx
      have hx' : 0 < x.1 := by
        have hxprod := Nat.mem_divisorsAntidiagonal.mp hx
        by_contra! h
        have : x.1 = 0 := Nat.eq_zero_of_le_zero h
        simp [this] at hxprod
        exact hxprod.2 hxprod.1.symm
      have hf := lg_F hx'
      have hf' : |fibLog x.1 - (.id : ArithmeticFunction ℝ) x.1| ≤ 2 := by
        change |lg (Nat.fib x.1) - (x.1:ℝ)| ≤ _
        exact abs_le.mpr ⟨by simpa [F] using (show -2 ≤ lg (F x.1)-(x.1:ℝ) by linarith [hf.1]),
          by simpa [F] using (show lg (F x.1)-(x.1:ℝ) ≤ 2 by linarith [hf.2])⟩
      have hμ : |(μ x.2:ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n:=x.2)
      rw [abs_mul]
      exact (mul_le_mul hf' hμ (abs_nonneg _) (by norm_num)).trans (by norm_num)
    _ = _ := by rw [← Nat.map_div_right_divisors]; simp [nsmul_eq_mul, mul_comm]

def tauPrefix (n : ℕ) : ℝ := ∑ d ∈ Ioc 0 n, (#d.divisors : ℝ)

theorem tauPrefix_eq (n : ℕ) : tauPrefix n = ∑ d ∈ Ioc 0 n, ((n/d:ℕ):ℝ) := by
  unfold tauPrefix
  exact_mod_cast (by simpa only [sigma_zero_apply] using sum_Ioc_sigma0_eq_sum_div n)

theorem tauPrefix_asymp : asymp tauPrefix 0 := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt (2/ε)
  have hK' : 0 < (K:ℝ) := (div_pos (by norm_num) hε).trans hK
  have hinv : 1/(K:ℝ) < ε/2 := by
    rw [div_lt_iff₀ hK']
    have h := (div_lt_iff₀ hε).mp hK
    linarith
  have hsmall : Tendsto (fun n : ℕ => (K:ℝ)*(1/(n:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (K:ℝ)
  filter_upwards [hsmall.eventually (gt_mem_nhds (show 0 < ε/2 by positivity)),
      eventually_gt_atTop (0:ℕ)] with n hn hnpos
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hnpos
  have he : tauPrefix n ≤ (K:ℝ)*n + (n:ℝ)^2/K := by
    rw [tauPrefix_eq]
    have hb (d : ℕ) (hd : d ∈ Ioc 0 n) :
        ((n/d:ℕ):ℝ) ≤ ((if d ≤ K then (n:ℝ) else 0) + (n:ℝ)/K) := by
      split_ifs with h
      · have h' : ((n/d:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.div_le_self _ _
        linarith [div_nonneg hn'.le hK'.le]
      · rw [zero_add]
        have hd' : 0 < (d:ℝ) := by exact_mod_cast (mem_Ioc.mp hd).1
        have hdiv : ((n/d:ℕ):ℝ) ≤ (n:ℝ)/d := by
          exact (le_div_iff₀ hd').mpr (by exact_mod_cast Nat.div_mul_le_self n d)
        exact hdiv.trans (div_le_div_of_nonneg_left hn'.le hK'
          (by exact_mod_cast (not_le.mp h).le))
    refine (sum_le_sum hb).trans ?_
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hc : #((Ioc 0 n).filter (· ≤ K)) ≤ K := by
      calc
        _ ≤ #(Ioc 0 K) := card_le_card fun d hd =>
          mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩
        _ = _ := by simp
    have hc' : (#((Ioc 0 n).filter (· ≤ K)):ℝ) ≤ K := by exact_mod_cast hc
    simp only [Nat.card_Ioc, Nat.sub_zero, sq, mul_div_assoc]
    gcongr
  rw [Real.dist_eq, sub_zero, ratio, abs_of_nonneg (div_nonneg (sum_nonneg
    (fun _ _ => Nat.cast_nonneg _)) (sq_nonneg _))]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right he (sq_nonneg _)) ?_
  have heq : ((K:ℝ)*n + (n:ℝ)^2/K)/(n:ℝ)^2 = K*(1/(n:ℝ)) + 1/K := by
    field_simp
  rw [heq]
  change (K:ℝ)*(1/(n:ℝ)) < ε/2 at hn
  linarith

def totientPrefix (P : ℕ → Prop) [DecidablePred P] (n : ℕ) : ℝ :=
  ∑ d ∈ (Ioc 0 n).filter P, (d.totient : ℝ)

theorem normalized_totient_error (P : ℕ → Prop) [DecidablePred P] :
    Tendsto (fun n : ℕ => (atomPrefix P n-totientPrefix P n)/(n:ℝ)^2) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have hzero : Tendsto (fun n : ℕ => 2*ratio tauPrefix n) atTop (𝓝 0) := by
    simpa using tauPrefix_asymp.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun n => ?_)
  change |(atomPrefix P n-totientPrefix P n)/(n:ℝ)^2| ≤ _
  rw [abs_div, abs_of_nonneg (sq_nonneg (n:ℝ)), ratio, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  unfold atomPrefix totientPrefix tauPrefix
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun d _ => atom_totient_error d).trans ?_)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun d _ _ => by positivity)

end FibonacciPrimary
