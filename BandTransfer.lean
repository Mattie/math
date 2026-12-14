module

public import Adjust

@[expose] public section

namespace Multiplicity
open Polynomial Real
variable {p H b : ℕ} [Fact p.Prime] {r ρ δ : ℝ} {g f : (PadicComplex p)[X]}

theorem band_cost (hb : 0 < b) (hρ : exp (-1/(b:ℝ)) ≤ ρ) :
    1 ≤ ρ^b * exp 1 := by
  have h := pow_le_pow_left₀ (exp_pos _).le hρ b
  rw [← exp_nat_mul,show (b:ℝ)*(-1/b) = -1 by field_simp] at h
  rw [exp_neg] at h
  rw [mul_comm]
  exact (inv_le_iff_one_le_mul₀' (exp_pos _)).mp h

theorem band_transfer (hr : 0 < r) (hρ : r ≤ ρ) (h1 : ρ ≤ 1)
    (hc : 1 ≤ ρ^b * exp 1)
    (he : gn 1 (f-X^H*g) ≤ δ) (hd : (r^b)^2 ≤ δ) (hf : gn r f ≤ r^(H+b)) :
    gn ρ (f-X^H*g) ≤ ρ^H * (exp 1 * δ) := by
  have h0 := hr.trans_le hρ
  have hd0 := (sq_nonneg _).trans hd
  apply gn_index_bound h0
  intro j
  have ha : ‖(f-X^H*g).coeff j‖ * ρ^(j+b) ≤ ρ^H * δ := by
    by_cases h : H ≤ j+b
    · rw [mul_comm]
      exact mul_le_mul (pow_le_pow_of_le_one h0.le h1 h) ((coeff_gn _ _).trans he)
        (norm_nonneg _) (by positivity)
    rw [coeff_sub,coeff_X_pow_mul']
    simp only [show ¬H ≤ j by omega,ite_false,sub_zero]
    apply le_of_mul_le_mul_right _ (pow_pos hr j)
    rw [mul_right_comm _ (ρ^(j+b))]
    apply ((mul_le_mul_of_nonneg_right ((gn_index hr f j).trans hf)
      (by positivity : 0 ≤ ρ^(j+b)))).trans
    have hh : r^(H+b)*ρ^(j+b) ≤ ρ^H * (r^b)^2 * r^j := by
      have hi : r^(H-(j+b)) ≤ ρ^(H-(j+b)) := pow_le_pow_left₀ hr.le hρ _
      calc
        _ = r^(H-(j+b))*((r^b)^2*r^j*ρ^(j+b)) := by
          rw [← mul_assoc,← mul_assoc,← pow_mul,← pow_add,← pow_add,show H-(j+b)+b*2+j = H+b by omega]
        _ ≤ ρ^(H-(j+b))*((r^b)^2*r^j*ρ^(j+b)) := by gcongr
        _ = _ := by
          rw [← mul_assoc,mul_right_comm,← pow_add,Nat.sub_add_cancel (by omega),← mul_assoc]
    exact hh.trans (by gcongr)
  rw [pow_add,← mul_assoc] at ha
  calc
    _ ≤ ‖(f-X^H*g).coeff j‖ * ρ^j * (ρ^b*exp 1) := le_mul_of_one_le_right (by positivity) hc
    _ ≤ ρ^H * δ * exp 1 := by rw [← mul_assoc];gcongr
    _ = _ := by ring
end Multiplicity
