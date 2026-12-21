module

public import Cost

/- Explicit rational telescoping on both sides of the six-interval series. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Finset Filter Topology
namespace MeasureScout.Enclosure

open Savings

def low (z : ℝ) : ℝ :=
  z + z^2/2 + z^3/6 - z^5/30 + z^7/42 - z^9/30

def high (z : ℝ) : ℝ := low z + 5*z^11/66

set_option maxHeartbeats 1400000 in
lemma low_step (x : ℝ) (hx : 0 < x) :
    low x⁻¹ - low (x+1)⁻¹ ≤ 1/x^2 := by
  have he : 1/x^2 - (low x⁻¹ - low (x+1)⁻¹) =
      (175*x^6+525*x^5+709*x^4+543*x^3+247*x^2+63*x+7) /
        (210*x^9*(x+1)^9) := by
    unfold low
    field_simp
    ring
  rw [← sub_nonneg, he]
  positivity

set_option maxHeartbeats 1800000 in
lemma high_step (x : ℝ) (hx : 0 < x) :
    1/x^2 ≤ high x⁻¹ - high (x+1)⁻¹ := by
  have he : high x⁻¹ - high (x+1)⁻¹ - 1/x^2 =
      (7601*x^8+30404*x^7+58388*x^6+68750*x^5+53570*x^4+
       28028*x^3+9548*x^2+1925*x+175) / (2310*x^11*(x+1)^11) := by
    unfold high low
    field_simp
    ring
  rw [← sub_nonneg, he]
  positivity

def arg (n k : ℕ) : ℝ := n + (k:ℝ)/168

def slope (f : ℝ → ℝ) (n k : ℕ) := f (arg n k)⁻¹

lemma exact_term (n k : ℕ) : Savings.kernel (168*n+k) = 1/(arg n k)^2 := by
  unfold Savings.kernel arg
  push_cast
  rw [show (n:ℝ) + k / 168 = (168*n+k:ℝ)/168 by ring, div_pow, div_pow]
  rw [div_div_eq_mul_div, one_mul]

lemma arg_next (n k : ℕ) : arg (n+1) k = arg n k + 1 := by
  unfold arg
  push_cast
  ring

lemma one_low (n k : ℕ) (hk : 0 < k) :
    slope low n k - slope low (n+1) k ≤ Savings.kernel (168*n+k) := by
  rw [slope,slope,arg_next,exact_term]
  exact low_step _ (by unfold arg; positivity)

lemma one_high (n k : ℕ) (hk : 0 < k) :
    Savings.kernel (168*n+k) ≤ slope high n k - slope high (n+1) k := by
  rw [slope,slope,arg_next,exact_term]
  exact high_step _ (by unfold arg; positivity)

def residual (f g : ℝ → ℝ) (n : ℕ) : ℝ :=
    (slope f n 24 - slope g n 28) +
    (slope f n 48 - slope g n 56) +
    (slope f n 72 - slope g n 84) +
    (slope f n 96 - slope g n 105) +
    (slope f n 120 - slope g n 126) +
    (slope f n 144 - slope g n 147)

lemma lower_step (n : ℕ) :
    residual low high n - residual low high (n+1) ≤ bundle Savings.kernel n := by
  unfold bundle residual
  linarith only [one_low n 24 (by decide), one_high n 28 (by decide),
    one_low n 48 (by decide), one_high n 56 (by decide),
    one_low n 72 (by decide), one_high n 84 (by decide),
    one_low n 96 (by decide), one_high n 105 (by decide),
    one_low n 120 (by decide), one_high n 126 (by decide),
    one_low n 144 (by decide), one_high n 147 (by decide)]

lemma upper_step (n : ℕ) :
    bundle Savings.kernel n ≤ residual high low n - residual high low (n+1) := by
  unfold bundle residual
  linarith only [one_high n 24 (by decide), one_low n 28 (by decide),
    one_high n 48 (by decide), one_low n 56 (by decide),
    one_high n 72 (by decide), one_low n 84 (by decide),
    one_high n 96 (by decide), one_low n 105 (by decide),
    one_high n 120 (by decide), one_low n 126 (by decide),
    one_high n 144 (by decide), one_low n 147 (by decide)]

lemma slope_zero {f : ℝ → ℝ} (hf : Continuous f) (hz : f 0 = 0) (k : ℕ) :
    Tendsto (fun n => slope f n k) atTop (𝓝 0) := by
  have h : Tendsto (fun n => arg n k) atTop atTop :=
    tendsto_atTop_add_const_right _ ((k:ℝ)/168) tendsto_natCast_atTop_atTop
  have hh := ((hf.tendsto 0).comp (tendsto_inv_atTop_zero.comp h))
  rw [hz] at hh
  exact hh

lemma residual_zero {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hz : f 0 = 0) (hw : g 0 = 0) : Tendsto (residual f g) atTop (𝓝 0) := by
  have h := (((((((slope_zero hf hz 24).sub (slope_zero hg hw 28)).add
    ((slope_zero hf hz 48).sub (slope_zero hg hw 56))).add
    ((slope_zero hf hz 72).sub (slope_zero hg hw 84))).add
    ((slope_zero hf hz 96).sub (slope_zero hg hw 105))).add
    ((slope_zero hf hz 120).sub (slope_zero hg hw 126))).add
    ((slope_zero hf hz 144).sub (slope_zero hg hw 147)))
  simp only [sub_zero, add_zero] at h
  exact h

def upto (n : ℕ) := ∑ j ∈ range n, bundle Savings.kernel j

lemma upto_limits : Tendsto upto atTop (𝓝 I) := bundle_sum.hasSum.tendsto_sum_nat

lemma bracket (n : ℕ) :
    upto n + residual low high n ≤ I ∧ I ≤ upto n + residual high low n := by
  have hl : Continuous low := by unfold low; fun_prop
  have hu : Continuous high := by unfold high low; fun_prop
  have hz : low 0 = 0 := by norm_num [low]
  have hw : high 0 = 0 := by norm_num [high,low]
  have h1 : Monotone (fun m => upto m + residual low high m) := by
    apply monotone_nat_of_le_succ
    intro m
    simp only [upto,sum_range_succ]
    linarith only [lower_step m]
  have h2 : Antitone (fun m => upto m + residual high low m) := by
    apply antitone_nat_of_succ_le
    intro m
    simp only [upto,sum_range_succ]
    linarith only [upper_step m]
  have h3 := upto_limits.add (residual_zero hl hu hz hw)
  have h4 := upto_limits.add (residual_zero hu hl hw hz)
  rw [add_zero] at h3 h4
  exact ⟨ge_of_tendsto h3 ((eventually_ge_atTop n).mono fun _ hk => h1 hk),
    le_of_tendsto h4 ((eventually_ge_atTop n).mono fun _ hk => h2 hk)⟩

end MeasureScout.Enclosure
