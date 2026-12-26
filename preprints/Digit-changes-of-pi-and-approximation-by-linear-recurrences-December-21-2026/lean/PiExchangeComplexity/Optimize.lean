/- Adapted from Mick Darling, PiExchangeComplexity, ebcafabf (Apache-2.0).
Optimize using the quadratic loss in the dyadic parameter. -/
import PiExchangeComplexity.Growth
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace PiExchange
open Real Filter
open scoped Topology

noncomputable def F (N : ℕ) : ℝ :=
  log N ^ (3/2:ℝ) / log (log N)

private def Q (r a : ℕ) := 2*r*(241 * 409600) * (a+6)^2 * H a^2

private theorem chooseScale (r a₀ J : ℕ) (hr : 0 < r) (hj : Q r a₀ ≤ J) :
    ∃ a, a₀ ≤ a ∧ 2*r*(dim a*ell a) ≤ J ∧ H a ≤ J ∧ J < Q r (a+1) := by
  have low (a : ℕ) : H a ≤ Q r a := by
    unfold Q
    exact (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) (H a)).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  let s := (Finset.range (J+1)).filter (fun a => Q r a ≤ J)
  have mem (a : ℕ) (h : Q r a ≤ J) : a ∈ s := by
    have : a < J := (Nat.lt_two_pow_self (n := a)).trans_le ((low a).trans h)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩
  have ne : s.Nonempty := ⟨a₀,mem a₀ hj⟩
  let a := s.max' ne
  have hm := (Finset.mem_filter.mp (s.max'_mem ne)).2
  have h : Q r a ≤ J := hm
  refine ⟨a,Finset.le_max' _ _ (mem a₀ hj),?_,(low a).trans h,?_⟩
  · exact (Nat.mul_le_mul_left (2*r) (loss_bound a)).trans
      (by simpa only [Q,mul_assoc] using h)
  · by_contra! fail
    exact (Nat.not_succ_le_self a) (Finset.le_max' _ _ (mem _ fail))

private theorem baseLogs {N : ℕ} (h : 16 ≤ N) :
    (1:ℝ) ≤ log (log N) ∧ log N ≤ 2*(Nat.log 2 N:ℝ) ∧
    (Nat.log 2 N:ℝ) ≤ 2*log N := by
  have nh : 0 < N := by omega
  have np : (0:ℝ) < N := by positivity
  have nj := Nat.pow_log_le_self 2 nh.ne'
  have nj' := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have l := Real.log_le_log (by positivity)
    (show (2:ℝ)^Nat.log 2 N ≤ N by exact_mod_cast nj)
  have u := Real.log_lt_log np (show (N:ℝ) < 2^(Nat.log 2 N + 1) by exact_mod_cast nj')
  rw [Real.log_pow] at l u
  push_cast at u
  have j : 4 ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le (by decide) nh.ne').mpr h
  have j' : (4:ℝ) ≤ Nat.log 2 N := by exact_mod_cast j
  have logL := mul_lt_mul_of_pos_left Real.log_two_gt_d9
    (show (0:ℝ) < Nat.log 2 N by linarith)
  have logU := mul_lt_mul_of_pos_left Real.log_two_lt_d9
    (show (0:ℝ) < Nat.log 2 N + 1 by linarith)
  refine ⟨?_,by linarith, by linarith⟩
  exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])

private theorem square (x : ℝ) (hx : 0 < x) :
    (x ^ (3/2:ℝ)) ^ 2 = x ^ 3 := by
  rw [← Real.rpow_mul_natCast hx.le]
  norm_num

theorem optimize (r a₀ : ℕ) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∃ a, a₀ ≤ a ∧
      2*r*(dim a*ell a) ≤ Nat.log 2 N ∧ F N ≤ C * H a * (Nat.log 2 N:ℝ) := by
  let K : ℝ := 2*r*(241 * 409600)*16^2*2^2*8
  have kp : 0 < K := by unfold K; positivity
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max 16 (2^Q r a₀))] with N hN
  have nh : 16 ≤ N := (le_max_left ..).trans hN
  have hj := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : N ≠ 0)).mpr
    ((le_max_right ..).trans hN)
  obtain ⟨a,lo,cap,ha,hfail⟩ := chooseScale r a₀ _ hr hj
  refine ⟨a,lo,cap,?_⟩
  obtain ⟨log1,j1,j2⟩ := baseLogs nh
  have np := Real.log_pos (by exact_mod_cast (show 1 < N by omega) : (1:ℝ) < N)
  have lp : 0 < log (log N) := by linarith
  have hp : (0:ℝ) < H a := by exact_mod_cast Hpos a
  have upper : (a:ℝ)+1+6 ≤ 16*log (log N) := by
    have ht := Real.log_le_log hp ((show (H a:ℝ) ≤ Nat.log 2 N by exact_mod_cast ha).trans j2)
    rw [Real.log_mul (by norm_num) np.ne',H,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at ht
    linarith [Real.log_two_lt_d9,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (Nat.cast_nonneg (α := ℝ) a)]
  have hJ : (Nat.log 2 N:ℝ) ≤ 2*r*(241*409600)*(16*log (log N))^2*(2*(H a:ℝ))^2 := by
    have h : (Nat.log 2 N:ℝ) ≤ Q r (a+1) := by exact_mod_cast hfail.le
    rw [Q,show H (a+1) = 2 * H a by simp [H,pow_succ']] at h
    push_cast at h
    exact h.trans (by gcongr; norm_num)
  have kc : K ≤ (K+1)^2 := by
    exact (by linarith : K ≤ K+1).trans (le_self_pow₀ (by linarith) (by decide))
  unfold F
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_pow_le_pow_left₀ (show (2:ℕ) ≠ 0 by decide) (by positivity)
  rw [square _ np,mul_pow,mul_pow,mul_pow]
  calc
    _ ≤ (2*(Nat.log 2 N:ℝ))^3 := pow_le_pow_left₀ np.le j1 _
    _ = 8*((Nat.log 2 N:ℝ)^2) * Nat.log 2 N := by ring
    _ ≤ _ := by
      have h₁ := mul_le_mul_of_nonneg_left hJ (show 0 ≤ 8*(Nat.log 2 N:ℝ)^2 by positivity)
      have h₂ := mul_le_mul_of_nonneg_right kc
        (show 0 ≤ (H a:ℝ)^2 * (Nat.log 2 N:ℝ)^2 * log (log N)^2 by positivity)
      unfold K at *
      linarith only [h₁,h₂]

end PiExchange
