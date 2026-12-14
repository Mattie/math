module

public import Radial

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p m k t : ℕ} [Fact p.Prime] {r s : ℝ} {f : (PadicComplex p)[X]}

theorem gn_index (hr : 0 < r) (f : (PadicComplex p)[X]) (j : ℕ) :
    ‖f.coeff j‖ * r^j ≤ gn r f := f.le_gaussNorm (NormedField.toAbsoluteValue _) hr.le j

theorem last_ne_poly (h : Last (f : PowerSeries (PadicComplex p)) s k) : f ≠ 0 := by
  intro e
  have := h.pos
  simp [e,weight] at this

theorem gn_compare (hr : 0 < r) (hrs : r ≤ s)
    (h : Last (f : PowerSeries (PadicComplex p)) s k) :
    gn s f * r^k ≤ gn r f * s^k := by
  rw [gn_of_last (hr.trans_le hrs) h,weight,coeff_coe,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (gn_index hr _ _) (pow_nonneg (hr.le.trans hrs) _)

theorem gn_high (hr : 0 < r) (hr1 : r ≤ 1)
    (h : Last (f : PowerSeries (PadicComplex p)) r t) (ht : m ≤ t)
    (hf : gn 1 f = 1) : gn r f ≤ r^m := by
  rw [gn_of_last hr h,weight,coeff_coe]
  exact (mul_le_of_le_one_left (by positivity) ((coeff_gn _ _).trans hf.le)).trans
    (pow_le_pow_of_le_one hr.le hr1 ht)

theorem gn_outer (hr : 0 < r) (hr1 : r ≤ 1) (hs : 1 ≤ s)
    (h : Last (f : PowerSeries (PadicComplex p)) s k) :
    gn 1 f * r^k ≤ gn r f := by
  obtain ⟨j,_,hj⟩ := poly_last one_pos (last_ne_poly h)
  have e := gn_compare hr hr1 hj
  rw [one_pow,mul_one] at e
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr1 (hj.mono h one_pos hs))
    (gn_nonneg one_pos _)).trans e

theorem gn_index_bound (_hr : 0 < r) {a : ℝ} (h : ∀ i, ‖f.coeff i‖ * r^i ≤ a) :
    gn r f ≤ a := by
  obtain ⟨i,hi⟩ := f.exists_eq_gaussNorm (NormedField.toAbsoluteValue _) r
  rw [gn,hi]
  exact h i
end Multiplicity
