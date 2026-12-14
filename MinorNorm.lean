module

public import Large

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p n : ℕ} [Fact p.Prime]

theorem det_gn (M : Matrix (Fin n) (Fin n) (PadicComplex p)[X])
    (h : ∀ i j, gn 1 (M i j) ≤ 1) : gn 1 M.det ≤ 1 := by
  rw [Matrix.det_apply', ← mul_one (gn _ _)]
  apply gn_sum_weight one_pos zero_le_one zero_le_one
  intro σ _
  rw [mul_one,gn_mul one_pos]
  exact (mul_le_of_le_one_left (gn_nonneg one_pos _) (gn_int _)).trans
    (gn_prod_le_one _ _ fun i => h _ _)

theorem minor_norm (g : Fin n → (PadicComplex p)[X]) (J : Fin n → ℕ)
    (hg : ∀ i, gn 1 (g i) ≤ 1) : ‖minor g J‖ ≤ 1 := by
  rw [← gn_C 1,minor,RingHom.map_det]
  apply det_gn
  intro i j
  change gn 1 (C ((g j).coeff (J i))) ≤ 1
  rw [gn_C]
  exact (coeff_gn _ _).trans (hg _)

theorem cofac_norm (g : Fin n → (PadicComplex p)[X]) (f : (PadicComplex p)[X])
    (J : Fin n → ℕ) (hg : ∀ i, gn 1 (g i) ≤ 1) (hf : gn 1 f ≤ 1) (j : Fin (n+1)) :
    ‖cofac (appendCol g f) J j‖ ≤ 1 := by
  have h (i : Fin (n+1)) : gn 1 (appendCol g f i) ≤ 1 := by
    cases i using Fin.lastCases <;> simp [hf,hg]
  rw [cofac,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact minor_norm _ _ (fun i => h _)
end Multiplicity
