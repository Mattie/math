module

public import Triple
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace Multiplicity
open Real Polynomial
variable {p b : ℕ} [Fact p.Prime] {r T : ℝ}

noncomputable def minorVal (g h : (PadicComplex p)[X]) (i j : ℕ) :=
  ‖h.coeff i * g.coeff j - h.coeff j * g.coeff i‖

def MinorCap (g h : (PadicComplex p)[X]) (r P : ℝ) : Prop :=
  ∀ i j, minorVal g h i j * r^(i+j) ≤ P

theorem tilt_max {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    u^2 * exp (-2/v*u) ≤ v^2 * exp (-2/v*v) := by
  have h := add_one_le_exp (u/v-1)
  rw [sub_add_cancel,div_le_iff₀ hv] at h
  have h' := pow_le_pow_left₀ hu h 2
  apply (mul_le_mul_of_nonneg_right h' (exp_pos (-2/v*u)).le).trans
  rw [mul_pow,← exp_nat_mul,mul_comm _ (v^2),mul_assoc,← exp_add]
  push_cast
  exact le_of_eq (by congr 2;field_simp;ring)

theorem tilt_bound {b S t : ℕ} (hb : 0 < b) {a c : ℝ} (hc : 0 ≤ c)
    (h : a / (2*(b:ℝ)+t)^2 ≤ c / (2*(b:ℝ)+S)^2) :
    a * exp (-2/(2*(b:ℝ)+S))^t ≤ c * exp (-2/(2*(b:ℝ)+S))^S := by
  have hx : a ≤ (c/(2*(b:ℝ)+S)^2)*(2*(b:ℝ)+t)^2 := (div_le_iff₀ (by positivity)).mp h
  have he := tilt_max (by positivity : 0 ≤ 2*(b:ℝ)+t) (by positivity : 0 < 2*(b:ℝ)+S)
  rw [mul_add,exp_add,mul_add (-2 / (2*(b:ℝ)+S)) _ (S:ℝ),exp_add,mul_left_comm _ _ (exp (-2/(2*(b:ℝ)+S)*t)),
    mul_left_comm _ _ (exp (-2/(2*(b:ℝ)+S)*S))] at he
  have he' := le_of_mul_le_mul_left he (exp_pos _)
  rw [← exp_nat_mul,← exp_nat_mul,mul_comm (t:ℝ),mul_comm (S:ℝ)]
  apply (mul_le_mul_of_nonneg_right hx (exp_pos _).le).trans
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ c/(2*(b:ℝ)+S)^2)).trans
    (by rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)])
end Multiplicity
