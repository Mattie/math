module

public import Charge
public import CombineRadial

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p n k m t H : ℕ} [Fact p.Prime] {r s δ : ℝ}

theorem charged (g : Fin (n+1) → (PadicComplex p)[X]) (f : (PadicComplex p)[X])
    (c : Fin (n+1) → PadicComplex p)
    (hr : 0 < r) (hr1 : r ≤ 1) (hs : 1 ≤ s)
    (hg : ∀ i, gn 1 (g i) ≤ 1) (hc : ∀ i, ‖c i‖ ≤ 1)
    (hf : gn 1 f = 1) (ht : Last (f : PowerSeries (PadicComplex p)) r t) (hm : m ≤ t)
    (hw : Last (initial (appendCol g f) : PowerSeries (PadicComplex p)) s k)
    (he : gn 1 (f-X^H*lin g c) ≤ δ) :
    gn 1 (initial (appendCol g f)) * r^(k+tri (n+2)) ≤
      r^m * max (r^(H-m+(m-H))) δ := by
  rw [pow_add,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (gn_outer hr hr1 hs hw) (by positivity : 0 ≤ r^tri (n+2))).trans
  have hfr := gn_high hr hr1 ht hm hf
  have hw' := radial_aug hr hr1 g f hg
  by_cases h : m ≤ H
  · rw [Nat.sub_eq_zero_of_le h,add_zero]
    exact hw'.trans (charge_forward hr hr1 ht hm hf he)
  by_cases hδ : δ < 1
  · have hz := close_gn (he.trans_lt (hδ.trans_eq hf.symm))
    rw [gn_mul one_pos,gn_pow one_pos,gn_X,one_pow,one_mul,hf] at hz
    rw [Nat.sub_eq_zero_of_le (by omega : H ≤ m),zero_add,mul_comm (r^m)]
    exact (radial_combo hr hr1 g f c hg hc hz).trans
      (mul_le_mul (charge_backward hr hr1 hz hfr he) hfr (gn_nonneg hr _) (by positivity))
  exact (hw'.trans hfr).trans (le_mul_of_one_le_right (by positivity)
    ((le_of_not_gt hδ).trans (le_max_right _ _)))
#print axioms charged
end Multiplicity
