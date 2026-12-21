module

public import Savings

/- Pass from the six exact floor intervals to a convergent series of elementary terms. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Finset Filter Topology
namespace MeasureScout.Savings

open Density Clearing

def kernel (k : ℕ) := (168/(k:ℝ))^2

def I : ℝ := ∑' j : ℕ, bundle kernel j

def C : ℝ := c * (64-I)

lemma account_limit (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => account n k / (n:ℝ)^2) atTop (𝓝 (c * kernel k)) := by
  have hm : Tendsto (fun n : ℕ => 168*n) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    omega
  have h := ((asymp_div B_zero B_asymp hk).comp hm).mul_const (168^2:ℝ)
  rw [show c * (1 / (k:ℝ)^2) * 168^2 = c * kernel k by
    unfold kernel; rw [div_pow]; ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_def, account, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

lemma bundle_limit (j : ℕ) :
    Tendsto (fun n : ℕ => bundle (account n) j / (n:ℝ)^2)
      atTop (𝓝 (c * bundle kernel j)) := by
  have h := (((((((account_limit (168*j+24) (by omega)).sub (account_limit (168*j+28) (by omega))).add
    ((account_limit (168*j+48) (by omega)).sub (account_limit (168*j+56) (by omega)))).add
    ((account_limit (168*j+72) (by omega)).sub (account_limit (168*j+84) (by omega)))).add
    ((account_limit (168*j+96) (by omega)).sub (account_limit (168*j+105) (by omega)))).add
    ((account_limit (168*j+120) (by omega)).sub (account_limit (168*j+126) (by omega)))).add
    ((account_limit (168*j+144) (by omega)).sub (account_limit (168*j+147) (by omega))))
  simpa only [bundle, sub_div, add_div, mul_sub, mul_add] using h

def majorant (j : ℕ) := 168^2 * (1 / ((j+1:ℕ):ℝ)^2)

lemma majorant_sum : Summable majorant := by
  have h := (summable_nat_add_iff 1).mpr hasSum_zeta_two.summable
  exact h.mul_left (168^2:ℝ)

lemma kernel_le (k j : ℕ) (hk : 0 < k) : kernel (168*j+k) ≤ majorant j := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have hl : ((j+1:ℕ):ℝ) ≤ ((168*j+k:ℕ):ℝ) := by exact_mod_cast (by omega : j+1 ≤ 168*j+k)
  unfold majorant kernel
  rw [div_pow, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) hl _)

lemma kernel_sum (k : ℕ) (hk : 0 < k) :
    Summable (fun j : ℕ => kernel (168*j+k)) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => kernel_le k j hk) majorant_sum

lemma bundle_sum : Summable (bundle kernel) := by
  exact (((((((kernel_sum 24 (by decide)).sub (kernel_sum 28 (by decide))).add
    ((kernel_sum 48 (by decide)).sub (kernel_sum 56 (by decide)))).add
    ((kernel_sum 72 (by decide)).sub (kernel_sum 84 (by decide)))).add
    ((kernel_sum 96 (by decide)).sub (kernel_sum 105 (by decide)))).add
    ((kernel_sum 120 (by decide)).sub (kernel_sum 126 (by decide)))).add
    ((kernel_sum 144 (by decide)).sub (kernel_sum 147 (by decide))))

lemma majorizes (n j : ℕ) (hn : 0 < n) :
    ‖bundle (account n) j / (n:ℝ)^2‖ ≤ majorant j := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨hp,hu⟩ := bundle_range n j
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hp (sq_nonneg _))]
  refine (div_le_div_of_nonneg_right hu (sq_nonneg _)).trans (le_trans ?_ (kernel_le 24 j (by decide)))
  rw [← div_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  have hm : (0:ℝ) < ((168*j+24:ℕ):ℝ) := by positivity
  rw [div_le_div_iff₀ hn' hm]
  exact_mod_cast Nat.div_mul_le_self (168*n) (168*j+24)

theorem savings_limit :
    Tendsto (fun n : ℕ => ∑' j : ℕ, bundle (account n) j / (n:ℝ)^2) atTop (𝓝 (c*I)) := by
  unfold I
  rw [← tsum_mul_left]
  exact tendsto_tsum_of_dominated_convergence majorant_sum bundle_limit
    ((eventually_gt_atTop 0).mono fun n hn j => majorizes n j hn)

lemma base_limit :
    Tendsto (fun n : ℕ => B (8*n) / (n:ℝ)^2) atTop (𝓝 (c*64)) := by
  have h := account_limit 21 (by decide)
  rw [show kernel 21 = 64 by norm_num [kernel]] at h
  exact h.congr' (Eventually.of_forall (fun n => by
    rw [account, show 168*n/21 = 8*n by omega]))

theorem mult_asymp : Tendsto (fun n : ℕ => lg (mult n) / (n:ℝ)^2) atTop (𝓝 C) := by
  unfold C
  rw [mul_sub]
  refine (base_limit.sub savings_limit).congr' ?_
  refine Eventually.of_forall (fun n => ?_)
  change B (8*n) / (n:ℝ)^2 - (∑' j : ℕ, bundle (account n) j / (n:ℝ)^2) = _
  rw [tsum_div_const (f:=bundle (account n)), ← sub_div, ← full_cost n, add_sub_cancel_right]

end MeasureScout.Savings
