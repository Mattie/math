module

public import FibonacciBound.Transfer
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Normed.Group.Tannery

/- Recover the asymptotic density of log lcm(F₁,…,Fₙ) using the
   summatory relation for factorials and the mass of its tail. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Finset Filter Topology
namespace MeasureScout.Density

def atom (d : ℕ) := lg (step Nat.fib d)

def B (n : ℕ) := ∑ d ∈ Ioc 0 n, atom d

def tail (a : ℕ → ℝ) (n : ℕ) := ∑ j ∈ range n, a (n/(j+2))

def ratio (a : ℕ → ℝ) (n : ℕ) := a n / (n:ℝ)^2

def asymp (a : ℕ → ℝ) (c : ℝ) := Tendsto (ratio a) atTop (𝓝 c)

def c : ℝ := 3 / π^2

def t : ℝ := π^2 / 6 - 1

lemma step_pos {d : ℕ} (hd : 0 < d) : 0 < step Nat.fib d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  apply Nat.pos_of_ne_zero
  intro h
  have h1 := step_mul Nat.fib k
  rw [h, zero_mul] at h1
  exact (pre_pos (u := Nat.fib) (fun _ h => Nat.fib_pos.mpr h) _).ne h1

lemma atom_nonneg {d : ℕ} (hd : 0 < d) : 0 ≤ atom d := by
  unfold atom lg
  rw [Rat.cast_natCast]
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast step_pos hd))
    (Real.log_pos Real.one_lt_goldenRatio).le

@[simp] lemma B_zero : B 0 = 0 := by simp [B]

lemma factorial_log (n : ℕ) :
    lg (ff n) = ∑ d ∈ Ioc 0 n, (n/d:ℕ) * atom d := by
  unfold atom lg
  rw [ff_steps (m:=n) (N:=n) le_rfl]
  push_cast
  rw [Real.log_prod, Finset.sum_div]
  · refine sum_congr rfl fun d _ => ?_
    rw [Real.log_pow, mul_div_assoc]
  · intro d hd
    exact pow_ne_zero _ (by exact_mod_cast (step_pos (mem_Ioc.mp hd).1).ne')

lemma B_expand (n k : ℕ) (hk : 0 < k) :
    B (n/k) = ∑ d ∈ Ioc 0 n, if k ≤ n/d then atom d else 0 := by
  have hh : (Ioc 0 n).filter (fun d => k ≤ n/d) = Ioc 0 (n/k) := by
    ext d
    simp only [mem_filter, mem_Ioc]
    by_cases h : 0 < d
    · rw [Nat.le_div_iff_mul_le h, Nat.le_div_iff_mul_le hk, Nat.mul_comm k]
      have := Nat.le_mul_of_pos_right d hk
      omega
    · simp [h]
  rw [← sum_filter, hh, B]

lemma factorial_identity (n : ℕ) :
    lg (ff n) = B n + tail B n := by
  have hh : lg (ff n) = ∑ j ∈ range (n+1), B (n/(j+1)) := by
    rw [factorial_log]
    simp_rw [B_expand n _ (Nat.succ_pos _)]
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    have hcut : (range (n+1)).filter (fun j => j+1 ≤ n/d) = range (n/d) := by
      ext j
      simp only [mem_filter, mem_range]
      have := Nat.div_le_self n d
      omega
    rw [← sum_filter, hcut, sum_const, card_range, nsmul_eq_mul]
  rw [hh,sum_range_succ', add_comm]
  simp [tail, Nat.add_assoc]

lemma B_bounds (n : ℕ) : 0 ≤ B n ∧ B n ≤ (n:ℝ)^2 := by
  have h (k : ℕ) : 0 ≤ B k :=
    sum_nonneg fun d hd => atom_nonneg (mem_Ioc.mp hd).1
  have ht : 0 ≤ tail B n := sum_nonneg (fun _ _ => h _)
  have hu := (lg_ff n).2
  rw [factorial_identity] at hu
  unfold tri at hu
  exact ⟨h _, by linarith [sq_nonneg (n:ℝ), Nat.cast_nonneg (α:=ℝ) n]⟩

lemma factorial_asymp : asymp (fun n => lg (ff n)) (1/2) := by
  have hL : Tendsto (fun n : ℕ => (1/2:ℝ) - 2/(n:ℝ)) atTop (𝓝 (1/2)) := by
    simpa using (tendsto_const_nhds (x := (1/2:ℝ))).sub
      ((tendsto_const_nhds (x:= (2:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    have h := (lg_ff n).1
    unfold tri at h
    change 1/2 - 2 / (n:ℝ) ≤ lg (ff n) / (n:ℝ)^2
    rw [le_div_iff₀ (by positivity)]
    field_simp
    nlinarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    have h := (lg_ff n).2
    unfold tri at h
    change lg (ff n) / (n:ℝ)^2 ≤ 1/2
    rw [div_le_iff₀ (by positivity)]
    nlinarith

lemma t_bounds : 0 ≤ t ∧ t < 1 := by
  unfold t
  constructor <;> nlinarith [pi_gt_d2, pi_lt_d2, pi_pos]

lemma t_sum : HasSum (fun j : ℕ => 1 / ((j+2:ℕ):ℝ)^2) t := by
  apply (hasSum_nat_add_iff (f:=fun j : ℕ => 1 / (j:ℝ)^2) 2).mpr
  simpa [t, sum_range_succ] using hasSum_zeta_two

lemma c_eq : 1/2 - c - c*t = 0 := by
  unfold c t
  field_simp [Real.pi_pos.ne']
  ring

lemma div_limit {d : ℕ} (hd : 0 < d) :
    Tendsto (fun n : ℕ => n/d) atTop atTop := by
  refine tendsto_atTop.2 (fun k => ?_)
  filter_upwards [eventually_ge_atTop (k*d)] with n hn
  exact (Nat.le_div_iff_mul_le hd).mpr hn

lemma ratio_limit {d : ℕ} (hd : 0 < d) :
    Tendsto (fun n : ℕ => ((n/d:ℕ):ℝ) / (n:ℝ)) atTop (𝓝 (1 / (d:ℝ))) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hlo : Tendsto (fun n : ℕ => 1 / (d:ℝ) - 1 / (n:ℝ)) atTop (𝓝 (1 / (d:ℝ))) := by
    simpa using (tendsto_const_nhds (x:=1/(d:ℝ))).sub
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hl : (n:ℝ) < (d:ℝ)*(((n/d:ℕ):ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ n hd
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    field_simp
    exact_mod_cast Nat.div_mul_le_self n d

lemma ratio_cancel {a : ℕ → ℝ} (ha : a 0 = 0) (k : ℕ) (n : ℝ) :
    ratio a k * ((k:ℝ)/n)^2 = a k / n^2 := by
  by_cases hk : k = 0
  · simp [hk, ha, ratio]
  rw [ratio, div_pow, ← mul_div_assoc, div_mul_cancel₀ _ (by positivity)]

lemma asymp_div {a : ℕ → ℝ} {x : ℝ} (ha : a 0 = 0) (hx : asymp a x)
    {d : ℕ} (hd : 0 < d) :
    Tendsto (fun n : ℕ => a (n/d) / (n:ℝ)^2) atTop (𝓝 (x * (1 / (d:ℝ)^2))) := by
  have h := (Tendsto.comp hx (div_limit hd)).mul ((ratio_limit hd).pow 2)
  simp only [Function.comp_def, ratio_cancel ha] at h
  simpa only [div_pow, one_pow] using h

lemma tail_tsum {a : ℕ → ℝ} (ha : a 0 = 0) (n : ℕ) :
    ratio (tail a) n = ∑' j : ℕ, a (n/(j+2)) / (n:ℝ)^2 := by
  rw [ratio, tail, sum_div, tsum_eq_sum (s:=range n)]
  intro j hj
  have hlo : n < j+2 := by simp at hj; omega
  rw [Nat.div_eq_of_lt hlo, ha, zero_div]

lemma asymp_tail {a : ℕ → ℝ} {x : ℝ} (ha : a 0 = 0) (hx : asymp a x) :
    asymp (tail a) (x*t) := by
  obtain ⟨M, hM⟩ := (Tendsto.norm hx).bddAbove_range
  have hbound (n : ℕ) : ‖ratio a n‖ ≤ M := hM (Set.mem_range_self _)
  have hnon : 0 ≤ M := (norm_nonneg _).trans (hbound 0)
  unfold asymp
  rw [show ratio (tail a) = _ from funext (tail_tsum ha), ← (t_sum.mul_left x).tsum_eq]
  refine tendsto_tsum_of_dominated_convergence (t_sum.summable.mul_left M)
    (fun j => asymp_div ha hx (by omega : 0 < j+2)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn j
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let d := j+2
  have hd : (0:ℝ) < d := by exact_mod_cast (show 0 < d by unfold d; omega)
  rw [← ratio_cancel ha, norm_mul, Real.norm_eq_abs (_ ^ 2 : ℝ), abs_of_nonneg (sq_nonneg _)]
  apply mul_le_mul (hbound _) _ (sq_nonneg _) hnon
  change (((n/d:ℕ):ℝ) / (n:ℝ)) ^ 2 ≤ 1 / (d:ℝ)^2
  have hh : ((n/d:ℕ):ℝ) / (n:ℝ) ≤ 1 / (d:ℝ) := by
    field_simp
    exact_mod_cast Nat.div_mul_le_self n d
  simpa [div_pow] using pow_le_pow_left₀ (by positivity) hh 2

def mainTerm (n : ℕ) : ℝ := c * (n:ℝ)^2

def defect (n : ℕ) := |lg (ff n) - mainTerm n - tail mainTerm n|

lemma asymp_main : asymp mainTerm c := by
  unfold asymp
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [ratio, mainTerm, mul_div_cancel_right₀ _ (by positivity)]

@[simp] lemma main_zero : mainTerm 0 = 0 := by simp [mainTerm]

lemma defect_asymp : asymp defect 0 := by
  have h := ((Tendsto.sub factorial_asymp asymp_main).sub
    (asymp_tail main_zero asymp_main)).abs
  rw [c_eq, abs_zero] at h
  refine h.congr' (Eventually.of_forall (fun n => ?_))
  simp only [ratio, defect, ← sub_div, abs_div, abs_of_nonneg (sq_nonneg (n:ℝ))]

lemma defect_zero : defect 0 = 0 := by
  simp [defect, tail, ff, factU, lg]

def upper (v : ℝ) : Prop :=
  ∃ a : ℕ → ℝ, a 0 = 0 ∧ asymp a v ∧ ∀ n, |B n - mainTerm n| ≤ a n

lemma upper_init : upper (1+c) := by
  refine ⟨fun n => (1+c)*(n:ℝ)^2, by simp, ?_, ?_⟩
  · unfold asymp
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [ratio,mul_div_cancel_right₀ _ (by positivity)]
  · intro n
    have hm : 0 ≤ mainTerm n := by unfold mainTerm c; positivity
    have h := abs_sub (B n) (mainTerm n)
    rw [abs_of_nonneg (B_bounds n).1, abs_of_nonneg hm] at h
    unfold mainTerm at *
    linarith [(B_bounds n).2]

lemma upper_step {v : ℝ} (hv : upper v) : upper (v*t) := by
  obtain ⟨a,ha,hx,hb⟩ := hv
  refine ⟨fun n => defect n + tail a n, by simp [tail,defect_zero], ?_, ?_⟩
  · have h := Tendsto.add defect_asymp (asymp_tail ha hx)
    rw [zero_add] at h
    refine h.congr' (Eventually.of_forall (fun n => ?_))
    simp only [ratio, add_div]
  · intro n
    have hdiff : |tail B n - tail mainTerm n| ≤ tail a n := by
      unfold tail
      rw [← sum_sub_distrib]
      exact le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun _ _ => hb _)
    have he : B n - mainTerm n =
        (lg (ff n) - mainTerm n - tail mainTerm n) - (tail B n - tail mainTerm n) := by
      rw [factorial_identity]
      ring
    rw [he]
    exact (abs_sub _ _).trans (add_le_add le_rfl hdiff)

lemma upper_all (k : ℕ) : upper ((1+c)*t^k) := by
  induction k with
  | zero => simpa using upper_init
  | succ k ih => rw [pow_succ, ← mul_assoc]; exact upper_step ih

/-- The normalized log of the prefix least common multiple tends to 3/π². -/
theorem B_asymp : asymp B c := by
  have hk : Tendsto (fun k : ℕ => (1+c)*t^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one t_bounds.1 t_bounds.2).const_mul (1+c)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,hke⟩ := (hk.eventually (gt_mem_nhds hε)).exists
  obtain ⟨a,_,hx,hb⟩ := upper_all k
  filter_upwards [Tendsto.eventually hx (gt_mem_nhds hke), eventually_gt_atTop 0] with n hn hn'
  rw [Real.dist_eq]
  have h := div_le_div_of_nonneg_right (hb n) (sq_nonneg (n:ℝ))
  rw [← abs_of_nonneg (sq_nonneg (n:ℝ))] at h
  rw [← abs_div, sub_div, mainTerm, mul_div_cancel_right₀ _ (by positivity)] at h
  exact lt_of_le_of_lt h (by simpa [ratio, abs_of_nonneg (sq_nonneg (n:ℝ))] using hn)

lemma B_eq_log (n : ℕ) : B n = lg (pre Nat.fib n) := by
  rw [← step_product]
  unfold B atom lg
  push_cast
  rw [Real.log_prod, sum_div]
  exact fun _ hd => by exact_mod_cast (step_pos (mem_Ioc.mp hd).1).ne'

theorem log_lcm_asymp :
    Tendsto (fun n : ℕ => lg (pre Nat.fib n) / (n:ℝ)^2) atTop (𝓝 (3/π^2)) := by
  simp_rw [← B_eq_log]
  exact B_asymp

end MeasureScout.Density
