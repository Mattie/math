module

public import MinorDecay

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p n t H m : ℕ} [Fact p.Prime] {g : Fin (n+1) → (PadicComplex p)[X]}
  {f z : (PadicComplex p)[X]} {r δ : ℝ}

theorem charge_forward (hr : 0 < r) (hr1 : r ≤ 1)
    (ht : Last (f : PowerSeries (PadicComplex p)) r t) (hm : m ≤ t)
    (hf : gn 1 f = 1) (he : gn 1 (f-X^H*z) ≤ δ) :
    gn r f ≤ r^m * max (r^(H-m)) δ := by
  rw [gn_of_last hr ht,weight,coeff_coe]
  by_cases h : H ≤ t
  · apply (mul_le_of_le_one_left (by positivity) ((coeff_gn _ _).trans hf.le)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left _ δ) (by positivity : 0 ≤ r^m))
    rw [← pow_add]
    exact pow_le_pow_of_le_one hr.le hr1 (by omega)
  have hc := (coeff_gn _ t).trans he
  simp [coeff_X_pow_mul',h] at hc
  rw [mul_comm]
  exact mul_le_mul (pow_le_pow_of_le_one hr.le hr1 hm) (hc.trans (le_max_right _ _))
    (norm_nonneg _) (by positivity)

theorem charge_backward (hr : 0 < r) (hr1 : r ≤ 1)
    (hz : gn 1 z = 1) (hf : gn r f ≤ r^m) (he : gn 1 (f-X^H*z) ≤ δ) :
    gn r z ≤ max (r^(m-H)) δ := by
  apply gn_index_bound hr
  intro i
  by_cases h : m ≤ i+H
  · exact (mul_le_of_le_one_left (by positivity) ((coeff_gn z i).trans hz.le)).trans
      ((pow_le_pow_of_le_one hr.le hr1 (show m-H ≤ i by omega)).trans (le_max_left _ _))
  have hc := (coeff_gn _ (i+H)).trans he
  rw [coeff_sub,coeff_X_pow_mul] at hc
  have hx := IsUltrametricDist.norm_add_le_max (f.coeff (i+H)) (-(f.coeff (i+H)-z.coeff i))
  rw [← sub_eq_add_neg,sub_sub_cancel,norm_neg] at hx
  rcases le_max_iff.mp hx with ha|ha
  · apply le_trans _ (le_max_left _ δ)
    apply le_of_mul_le_mul_right _ (pow_pos hr H)
    rw [mul_assoc,← pow_add,← pow_add,Nat.sub_add_cancel (by omega)]
    exact (mul_le_mul_of_nonneg_right ha (by positivity)).trans ((gn_index hr _ _).trans hf)
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr.le hr1)).trans
    ((ha.trans hc).trans (le_max_right _ _))
end Multiplicity
