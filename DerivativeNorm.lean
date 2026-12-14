module

public import Common

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p : ℕ} [Fact p.Prime]

theorem gn_int (z : ℤ) : gn 1 (z:(PadicComplex p)[X]) ≤ 1 := by
  rw [← map_intCast (C : PadicComplex p →+* (PadicComplex p)[X]),gn_C]
  exact IsUltrametricDist.norm_intCast_le_one _ _

theorem gn_der (f : (PadicComplex p)[X]) :
    gn 1 (derivative f) ≤ gn 1 f := by
  have h := gn_ep f
  rw [ep,gn_mul one_pos,gn_X,one_mul] at h
  exact h

theorem gn_iter (f : (PadicComplex p)[X]) (i : ℕ) :
    gn 1 ((derivative^[i]) f) ≤ gn 1 f := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact (gn_der _).trans ih

theorem gn_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → (PadicComplex p)[X])
    (hf : ∀ i, gn 1 (f i) ≤ 1) : gn 1 (∏ i ∈ s, f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gn_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,gn_mul one_pos]
    exact (mul_le_of_le_one_left (gn_nonneg one_pos _) (hf i)).trans ih

theorem dshift (f : (PadicComplex p)[X]) (H i : ℕ) :
    gn 1 ((derivative^[i]) (X^H*f) - X^H*((derivative^[i]) f)) ≤
      ‖(H:PadicComplex p)‖ * gn 1 f := by
  induction i with
  | zero => simpa [gn_zero] using mul_nonneg (norm_nonneg (H:PadicComplex p)) (gn_nonneg one_pos f)
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have he (a b : (PadicComplex p)[X]) :
        derivative a-X^H*derivative b = derivative (a-X^H*b) + derivative (X^H)*b := by
      rw [map_sub,derivative_mul];ring
    rw [he]
    apply (gn_add_le one_pos _ _).trans
    apply max_le ((gn_der _).trans ih)
    rw [derivative_X_pow,gn_mul one_pos,gn_mul one_pos,gn_pow one_pos,gn_X,one_pow,mul_one]
    rw [gn_C]
    exact mul_le_mul_of_nonneg_left (gn_iter f i) (norm_nonneg _)
end Multiplicity
