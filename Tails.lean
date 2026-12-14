module

public import Pivot
public import RadialLast

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p n t m B : ℕ} [Fact p.Prime] {g : Fin (n+1) → (PadicComplex p)[X]}
  {f : (PadicComplex p)[X]} {J : Fin (n+1) → ℕ} {ε r : ℝ}

theorem ultra_sum_bound {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → PadicComplex p)
    (h : ∀ i, ‖a i‖ ≤ ε) : ‖∑ i, a i‖ ≤ ε := by
  have hu : IsNonarchimedean (norm : PadicComplex p → ℝ) := IsUltrametricDist.norm_add_le_max
  obtain ⟨i,_,hi⟩ := hu.finset_image_add_of_nonempty (g := a) Finset.univ_nonempty
  exact hi.trans (h i)

theorem tail_high (h : Pivot g J) (hg : ∀ i, gn 1 (g i) ≤ 1) (hf : gn 1 f = 1)
    (j : ℕ) (hl : ∀ i, ‖(g i).coeff j‖ ≤ ε)
    (hh : ‖minor (appendCol g f) (appendCol J j)‖ ≤ ε) : ‖f.coeff j‖ ≤ ε := by
  rw [← coeff_residual,residual_split,coeff_add,finsetSum_coeff,coeff_C_mul,h.det,one_mul] at hh
  have ha : ‖∑ i : Fin (n+1), (C (cofac (appendCol g f) J i.castSucc) * g i).coeff j‖ ≤ ε := by
    apply ultra_sum_bound
    intro i
    rw [coeff_C_mul,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (cofac_norm g f J hg hf.le _)).trans (hl i)
  generalize ∑ i : Fin (n+1), (C (cofac (appendCol g f) J i.castSucc) * g i).coeff j = x at *
  have hu := IsUltrametricDist.norm_add_le_max (-x) (x+f.coeff j)
  rw [neg_add_cancel_left,norm_neg] at hu
  exact hu.trans (max_le ha hh)

theorem tails (h : Pivot g J) (hg : ∀ i, gn 1 (g i) ≤ 1) (hf : gn 1 f = 1)
    (ht : ∀ i, (g i).coeff t = 0) (hf' : f.coeff t = 1) (hm : m ≤ t)
    (hε : ε < 1) (hr : 0 < r) (hr1 : r ≤ 1) (hrb : r^B ≤ ε) (hfr : gn r f ≤ r^m)
    (hbound : ∀ L : Fin (n+2) → ℕ, m+B ≤ ∑ i, L i → ‖minor (appendCol g f) L‖ ≤ ε) :
    (∀ i, J i ≤ B) ∧ (∀ i j, B < j → ‖(g i).coeff j‖ ≤ ε) ∧
      (∀ j, j < m-B ∨ m+B < j → ‖f.coeff j‖ ≤ ε) := by
  have hs : (∑ i, J i)+t < m+B := by
    by_contra! he
    have := hbound (appendCol J t) (by rwa [sum_aug])
    rw [pivot_augment g f ht hf',h.det,norm_one] at this
    exact hε.not_ge this
  have hl (i) (j : ℕ) (hj : B < j) : ‖(g i).coeff j‖ ≤ ε := by
    have he := hbound (appendCol (Function.update J i j) t)
      (by rw [sum_aug];have := sum_update_lower J i j;omega)
    rwa [pivot_augment g f ht hf',h.exchange] at he
  refine ⟨fun i => ?_,hl,fun j hj => ?_⟩
  · have := Finset.single_le_sum (f := J) (fun a _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  rcases hj with hj|hj
  · apply le_of_mul_le_mul_right _ (pow_pos hr j)
    exact ((gn_index hr f j).trans hfr).trans (by
      have h' := pow_le_pow_of_le_one hr.le hr1 (show B+j ≤ m by omega)
      rw [pow_add] at h'
      exact h'.trans (mul_le_mul_of_nonneg_right hrb (by positivity)))
  exact tail_high h hg hf j (fun i => hl i j (by omega))
    (hbound (appendCol J j) (by rw [sum_aug];omega))
end Multiplicity
