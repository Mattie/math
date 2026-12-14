module

public import Grow
public import Decay

@[expose] public section

namespace Multiplicity
open Real Filter

structure Ready (n m E : ℕ) (A : ℝ) : Prop where
  big : 4*(1+2^(n+1))+2 ≤ E
  one : 1 ≤ (E:ℝ)
  small : 2^(n+1)*E^3 < m
  large : 2*(tri (n+2):ℝ)*E ≤ m
  margin : (tri (n+2):ℝ)*(E+1+A)+4*E ≤ (E:ℝ)^2/2
  slope : 8/A ≤ (E:ℝ)
  cost : logLoss n * log E < E
  low : log m ≤ E
  high : log E ≤ 2*log (log m)
  logs : 1 ≤ log (log m)

theorem margin_bound {a A e : ℝ} (ha : 0 ≤ a) (hA : 0 < A) (he : 1 ≤ e)
    (h : 2*(a*(2+A)+4) ≤ e) :
    a*(e+1+A)+4*e ≤ e^2/2 := by
  have hl : e+1+A ≤ (2+A)*e := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_left hl ha,mul_le_mul_of_nonneg_right h (zero_le_one.trans he)]

theorem ready (n : ℕ) (A : ℝ) (ha : 0 < A) :
    ∀ᶠ m : ℕ in atTop, Ready n m (size m) A := by
  let a : ℝ := tri (n+2)
  have h0 : 0 ≤ a := Nat.cast_nonneg _
  filter_upwards [size_top.eventually (eventually_ge_atTop (4*(1+2^(n+1))+2)),
    size_real.eventually (eventually_ge_atTop 1),
    size_cube (2^(n+1)) (by positivity),size_cube (2*a+1) (by positivity),
    size_real.eventually (eventually_ge_atTop (2*(a*(2+A)+4))),
    size_real.eventually (eventually_ge_atTop (8/A)),
    size_log (logLoss n) (loss_nonneg n),size_large] with m hb he hs hl hh hy hc h
  refine ⟨hb,he,by exact_mod_cast hs,?_,margin_bound h0 ha he hh,hy,hc,h.2.1,h.2.2.2,h.1⟩
  have hp : (size m:ℝ) ≤ (size m:ℝ)^3 := le_self_pow₀ he (by decide)
  exact ((mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2*a)).trans
    (mul_le_mul_of_nonneg_right (by linarith : 2*a ≤ 2*a+1) (by positivity))).trans hl.le

theorem slope_bound {y A e : ℝ} (ha : 0 < A) (he : 1 ≤ e)
    (hs : 8/A ≤ e) (hy : A-2/e ≤ y) :
    A/2 ≤ y ∧ exp (-y) ≤ 1 ∧ -y*e^3 ≤ -4*e := by
  have he0 := zero_lt_one.trans_le he
  rw [div_le_iff₀ ha] at hs
  have h : 2/e ≤ A/2 := (div_le_iff₀ he0).mpr (by nlinarith)
  have h' : A/2 ≤ y := by linarith
  refine ⟨h',by rw [exp_le_one_iff];linarith,?_⟩
  have hh : 4 ≤ y*e := by nlinarith
  have hx : 4 ≤ y*e^2 := by nlinarith [mul_le_mul_of_nonneg_right hh he0.le]
  nlinarith only [mul_le_mul_of_nonneg_right hx he0.le]
end Multiplicity
