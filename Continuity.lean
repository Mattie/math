module

public import DerivativeNorm

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p n : ℕ} [Fact p.Prime] {ε : ℝ}

theorem gn_prod_diff {ι : Type*} (s : Finset ι) (f g : ι → (PadicComplex p)[X])
    (he : 0 ≤ ε) (hf : ∀ i, gn 1 (f i) ≤ 1) (hg : ∀ i, gn 1 (g i) ≤ 1)
    (h : ∀ i, gn 1 (f i-g i) ≤ ε) : gn 1 ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) ≤ ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [gn_zero] using he
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,
      show f i * (∏ j ∈ s,f j) - g i*(∏ j ∈ s,g j) =
        (f i-g i)*(∏ j ∈ s,f j)+g i*((∏ j ∈ s,f j)-(∏ j ∈ s,g j)) by ring]
    apply (gn_add_le one_pos _ _).trans
    rw [gn_mul one_pos,gn_mul one_pos]
    exact max_le ((mul_le_of_le_one_right (gn_nonneg one_pos _) (gn_prod_le_one s _ hf)).trans (h i))
      ((mul_le_of_le_one_left (gn_nonneg one_pos _) (hg i)).trans ih)

theorem gn_der_diff (f g : (PadicComplex p)[X]) (i : ℕ) :
    gn 1 ((derivative^[i]) f - (derivative^[i]) g) ≤ gn 1 (f-g) := by
  have e : (derivative^[i]) (f-g) = (derivative^[i]) f - (derivative^[i]) g := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [Function.iterate_succ_apply',ih,map_sub]
  rw [← e]
  exact gn_iter _ _

theorem init_diff (f g : Fin n → (PadicComplex p)[X])
    (he : 0 ≤ ε) (hf : ∀ i, gn 1 (f i) ≤ 1) (hg : ∀ i, gn 1 (g i) ≤ 1)
    (h : ∀ i, gn 1 (f i-g i) ≤ ε) : gn 1 (initial f-initial g) ≤ ε := by
  simp only [ordinary_init, Matrix.det_apply', Matrix.of_apply,← Finset.sum_sub_distrib]
  rw [← mul_one (gn _ _)]
  apply gn_sum_weight one_pos zero_le_one he
  intro σ _
  rw [mul_one,← mul_sub,gn_mul one_pos]
  apply (mul_le_of_le_one_left (gn_nonneg one_pos _) (gn_int _)).trans
  exact gn_prod_diff _ _ _ he (fun i => (gn_iter _ _).trans (hf i))
    (fun i => (gn_iter _ _).trans (hg i)) (fun i => (gn_der_diff _ _ _).trans (h i))
end Multiplicity
