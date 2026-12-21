module

public import PrimaryAtoms

@[expose] public section

noncomputable section
namespace FibonacciPrimary
open Finset Filter Topology MeasureScout MeasureScout.Density

def oldPrefix (n : ℕ) : ℝ := ∑ d ∈ Ioc 0 n, oldAtom d
def atomPrefix (P : ℕ → Prop) [DecidablePred P] (n : ℕ) : ℝ :=
  ∑ d ∈ (Ioc 0 n).filter P, atom d
def primaryPrefix (P : ℕ → Prop) [DecidablePred P] (n : ℕ) : ℝ :=
  ∑ d ∈ (Ioc 0 n).filter P, primaryAtom d

private theorem fib_le_two_pow (j : ℕ) : Nat.fib j ≤ 2^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    cases j with
    | zero => decide
    | succ j =>
      change Nat.fib (j+2) ≤ 2^(j+1+1)
      rw [Nat.fib_add_two, pow_succ]
      have hi := Nat.fib_le_fib_succ (n:=j)
      omega

private theorem prime_prefix_bound {n p : ℕ} (hp : p.Prime) :
    ((pre Nat.fib n).factorization p : ℝ)*logWeight p ≤
      (n:ℝ)*(Real.log 2 / Real.log Real.goldenRatio) := by
  obtain ⟨j,hj,he⟩ := pre_factorization_exists (n:=n) (p:=p)
  rw [he]
  by_cases hz : j = 0
  · simp [hz]
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by positivity)
      (Real.log_pos Real.one_lt_goldenRatio).le)
  have hj' : 0 < j := Nat.pos_of_ne_zero hz
  have hdiv := (hp.pow_dvd_iff_le_factorization (Nat.fib_pos.mpr hj').ne').mpr
    (le_rfl : (Nat.fib j).factorization p ≤ _)
  have hle := (Nat.le_of_dvd (Nat.fib_pos.mpr hj') hdiv).trans
    ((fib_le_two_pow j).trans (Nat.pow_le_pow_right (by decide) hj))
  have hlog := Real.log_le_log (x:= (p:ℝ)^((Nat.fib j).factorization p))
    (y:=(2:ℝ)^n) (pow_pos (by exact_mod_cast hp.pos) _) (by exact_mod_cast hle)
  rw [Real.log_pow, Real.log_pow] at hlog
  rw [logWeight, ← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hlog (Real.log_pos Real.one_lt_goldenRatio).le

theorem oldPrefix_bound (n : ℕ) :
    0 ≤ oldPrefix n ∧ oldPrefix n ≤
      (Nat.primeCounting n:ℝ)*((n:ℝ)*(Real.log 2 / Real.log Real.goldenRatio)) := by
  refine ⟨sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => weight_nonneg _ _)), ?_⟩
  calc
    _ ≤ ∑ d ∈ Ioc 0 n, ∑ p ∈ n.primesLE, weight d p := by
      apply sum_le_sum
      intro d hd
      apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => weight_nonneg d p)
      intro p hp
      obtain ⟨hp', ho⟩ := mem_filter.mp hp
      exact Nat.mem_primesLE.mpr
        ⟨(old_prime_le (mem_Ioc.mp hd).1 hp' ho).trans (mem_Ioc.mp hd).2,
          Nat.prime_of_mem_primeFactors hp'⟩
    _ = ∑ p ∈ n.primesLE, ((pre Nat.fib n).factorization p : ℝ)*logWeight p := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      have h : ∑ d ∈ Ioc 0 n, (step Nat.fib d).factorization p =
          (pre Nat.fib n).factorization p := by
        rw [← step_product Nat.fib n,
          Nat.factorization_prod (fun d hd => (step_pos (mem_Ioc.mp hd).1).ne')]
        induction (Ioc 0 n) using Finset.induction_on with
        | empty => simp
        | insert d s hds ih =>
          rw [sum_insert hds, sum_insert hds, add_apply, ih]
      simp only [weight, ← sum_mul, ← Nat.cast_sum, h]
    _ ≤ _ := by
      rw [← Nat.primesLE_card_eq_primeCounting, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum (fun p hp => prime_prefix_bound (Nat.prime_of_mem_primesLE hp))

theorem oldPrefix_asymp : asymp oldPrefix 0 := by
  let C := (Real.log 4 + 1)*(Real.log 2 / Real.log Real.goldenRatio)
  have hbound := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (ε:=1) (by norm_num))
  have hzero : Tendsto (fun n : ℕ => C/Real.log (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ ?_
  · exact Eventually.of_forall fun n => div_nonneg (oldPrefix_bound n).1 (sq_nonneg _)
  · filter_upwards [hbound, eventually_gt_atTop (1:ℕ)] with n hn hn'
    change (Nat.primeCounting ⌊(n:ℝ)⌋₊:ℝ) ≤ _ at hn
    rw [Nat.floor_natCast] at hn
    have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hnz : (n:ℝ) ≠ 0 := hnpos.ne'
    have hmul : 0 ≤ (n:ℝ)*(Real.log 2 / Real.log Real.goldenRatio) :=
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by positivity)
        (Real.log_pos Real.one_lt_goldenRatio).le)
    calc
      _ ≤ (((Nat.primeCounting n:ℝ)*((n:ℝ)*(Real.log 2 / Real.log Real.goldenRatio))) /
          (n:ℝ)^2) := div_le_div_of_nonneg_right (oldPrefix_bound n).2 (sq_nonneg _)
      _ ≤ ((Real.log 4 + 1)*(n:ℝ) / Real.log (n:ℝ))*
            ((n:ℝ)*(Real.log 2 / Real.log Real.goldenRatio))/(n:ℝ)^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn hmul) (sq_nonneg _)
      _ = _ := by unfold C; field_simp

theorem primary_asymp_of_atom {P : ℕ → Prop} [DecidablePred P] {a : ℝ}
    (h : asymp (atomPrefix P) a) : asymp (primaryPrefix P) a := by
  have hd : Tendsto (fun n : ℕ => (atomPrefix P n - primaryPrefix P n)/(n:ℝ)^2)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds oldPrefix_asymp ?_ ?_
    · exact Eventually.of_forall fun n => by
        apply div_nonneg _ (sq_nonneg _)
        unfold atomPrefix primaryPrefix
        rw [← sum_sub_distrib]
        apply sum_nonneg
        intro d hd
        rw [← atom_split d, add_sub_cancel_left]
        exact sum_nonneg fun p _ => weight_nonneg d p
    · exact Eventually.of_forall fun n => by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        unfold atomPrefix primaryPrefix oldPrefix
        rw [← sum_sub_distrib]
        simp_rw [← atom_split, add_sub_cancel_left]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun d _ _ => sum_nonneg fun p _ => weight_nonneg d p)
  have h' := h.sub hd
  rw [sub_zero] at h'
  exact h'.congr' (Eventually.of_forall fun n => by simp only [ratio, sub_div, sub_sub_cancel])

theorem primary_all_asymp : asymp (primaryPrefix (fun _ => True)) c := by
  apply primary_asymp_of_atom
  have he : atomPrefix (fun _ => True) = B := by
    funext n
    simp [atomPrefix, B]
  rw [he]
  exact B_asymp

end FibonacciPrimary
