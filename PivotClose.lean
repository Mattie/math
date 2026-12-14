module

public import MinorNorm
public import ChangeBasis

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p n B H : ℕ} [Fact p.Prime] {g : Fin n → (PadicComplex p)[X]}
  {f : (PadicComplex p)[X]} {J : Fin n → ℕ}

theorem close_coeffs (hJ : ∀ i, J i ≤ B) (hM : ‖minor g J‖ = 1)
    (hg : ∀ i, gn 1 (g i) ≤ 1) (hf : gn 1 f = 1)
    (hd : ∀ i, (g i).natDegree ≤ B) (hdf : f.natDegree ≤ B) (H : ℕ) :
    ∃ c : Fin n → PadicComplex p, (∀ i, ‖c i‖ ≤ 1) ∧
      gn 1 (f-lin g c) ≤ penalty (n+1) B *
        max (gn 1 (initial (appendCol g (X^H*f)))) ‖(H:PadicComplex p)‖ := by
  let a := minor g J
  let c := fun i : Fin n => -(cofac (appendCol g f) J i.castSucc) / a
  have ha : a ≠ 0 := norm_ne_zero_iff.mp (show ‖a‖ ≠ 0 by rw [hM];norm_num)
  refine ⟨c,fun i => ?_,?_⟩
  · unfold c
    rw [norm_div,norm_neg,hM,div_one]
    exact cofac_norm g f J hg hf.le _
  have he : C a*(f-lin g c) = residual g f J := by
    rw [residual_split,lin,mul_sub,Finset.mul_sum]
    have h' (i : Fin n) : C a*(C (c i)*g i) = -(C (cofac (appendCol g f) J i.castSucc)*g i) := by
      rw [← mul_assoc,← map_mul, show a*c i = -cofac (appendCol g f) J i.castSucc from
        mul_div_cancel₀ _ ha, map_neg, neg_mul]
    simp_rw [h']
    rw [Finset.sum_neg_distrib,sub_neg_eq_add,add_comm]
  have hr := residual_bound g f J hJ hd hdf
  rw [← he,gn_mul one_pos,gn_C,hM,one_mul] at hr
  have hs := shifted_le g f hg H
  rw [hf,mul_one] at hs
  exact hr.trans (mul_le_mul_of_nonneg_left hs (penalty_pos (n+1) B).le)

theorem lin_deg (hd : ∀ i, (g i).natDegree ≤ B) (c : Fin n → PadicComplex p) :
    (lin g c).natDegree ≤ B := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add];exact hd _)
end Multiplicity
