module

public import DerivativeNorm

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p n : ℕ} [Fact p.Prime]

theorem shift_error (g : Fin n → (PadicComplex p)[X]) (f : (PadicComplex p)[X])
    (hg : ∀ i, gn 1 (g i) ≤ 1) (H : ℕ) :
    gn 1 (initial (appendCol g (X^H*f)) - X^H * initial (appendCol g f)) ≤
      ‖(H:PadicComplex p)‖ * gn 1 f := by
  simp only [ordinary_init,Matrix.det_apply',Matrix.of_apply,Finset.mul_sum,← Finset.sum_sub_distrib]
  rw [← mul_one (gn _ _)]
  apply gn_sum_weight one_pos zero_le_one (mul_nonneg (norm_nonneg _) (gn_nonneg one_pos _))
  intro σ _
  simp only [mul_one,Fin.prod_univ_castSucc,append_high,append_low]
  let A := ∏ i : Fin n, (derivative^[(σ i.castSucc).val]) (g i)
  let k := (σ (Fin.last n)).val
  have ha : gn 1 A ≤ 1 :=
    gn_prod_le_one _ _ (fun i => (gn_iter _ _).trans (hg i))
  have hh (z : ℤ) :
      gn 1 ((z:(PadicComplex p)[X]) * (A * (derivative^[k]) (X^H*f)) - X^H * ((z:(PadicComplex p)[X]) * (A * (derivative^[k]) f))) ≤
        ‖(H:PadicComplex p)‖ * gn 1 f := by
    rw [show (z:(PadicComplex p)[X]) * (A * (derivative^[k]) (X^H*f)) -
          X^H * ((z:(PadicComplex p)[X]) * (A * (derivative^[k]) f)) =
        (z:(PadicComplex p)[X]) * (A * ((derivative^[k]) (X^H*f)-X^H*((derivative^[k]) f))) by ring,
      gn_mul one_pos,gn_mul one_pos]
    exact (mul_le_of_le_one_left (mul_nonneg (gn_nonneg one_pos _) (gn_nonneg one_pos _))
      (gn_int _)).trans ((mul_le_of_le_one_left (gn_nonneg one_pos _) ha).trans (dshift _ _ _))
  exact hh (Equiv.Perm.sign σ : ℤ)

theorem shifted_le (g : Fin n → (PadicComplex p)[X]) (f : (PadicComplex p)[X])
    (hg : ∀ i, gn 1 (g i) ≤ 1) (H : ℕ) :
    gn 1 (initial (appendCol g f)) ≤
      max (gn 1 (initial (appendCol g (X^H*f)))) (‖(H:PadicComplex p)‖ * gn 1 f) := by
  have h := (gn_sub one_pos (initial (appendCol g (X^H*f))) _).trans
    (max_le_max le_rfl (shift_error g f hg H))
  rwa [sub_sub_cancel, gn_mul one_pos,gn_pow one_pos,gn_X,one_pow,one_mul] at h
#print axioms shifted_le
end Multiplicity
