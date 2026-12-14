module

public import Clip
public import Continuity

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p n B m D H : ℕ} [Fact p.Prime] {ε : ℝ}

theorem lin_diff (g u : Fin n → (PadicComplex p)[X]) (c : Fin n → PadicComplex p)
    (he : 0 ≤ ε) (hc : ∀ i, ‖c i‖ ≤ 1) (h : ∀ i, gn 1 (g i-u i) ≤ ε) :
    gn 1 (lin g c-lin u c) ≤ ε := by
  rw [lin,lin,← Finset.sum_sub_distrib,← mul_one (gn _ _)]
  apply gn_sum_weight one_pos zero_le_one he
  intro i _
  rw [mul_one,← mul_sub,gn_mul one_pos,gn_C]
  exact (mul_le_of_le_one_left (gn_nonneg one_pos _) (hc _)).trans (h _)

theorem init_append_diff (g u : Fin n → (PadicComplex p)[X]) (f v : (PadicComplex p)[X])
    (he : 0 ≤ ε) (hg : ∀ i, gn 1 (g i) ≤ 1) (hu : ∀ i, gn 1 (u i) ≤ 1)
    (hf : gn 1 f ≤ 1) (hv : gn 1 v ≤ 1)
    (h : ∀ i, gn 1 (g i-u i) ≤ ε) (h' : gn 1 (f-v) ≤ ε) :
    gn 1 (initial (appendCol g f) - initial (appendCol u v)) ≤ ε := by
  apply init_diff _ _ he
  · intro i; cases i using Fin.lastCases <;> simp [hg,hf]
  · intro i; cases i using Fin.lastCases <;> simp [hu,hv]
  intro i; cases i using Fin.lastCases <;> simp [h,h']

theorem transfer_lin (g u : Fin n → (PadicComplex p)[X]) (f v : (PadicComplex p)[X])
    (H : ℕ) (c : Fin n → PadicComplex p) (he : 0 ≤ ε) (hc : ∀ i, ‖c i‖ ≤ 1)
    (h : ∀ i, gn 1 (g i-u i) ≤ ε) (h' : gn 1 (f-v) ≤ ε) {A : ℝ}
    (ha : ε ≤ A) (ht : gn 1 (v-X^H * lin u c) ≤ A) :
    gn 1 (f-X^H * lin g c) ≤ A := by
  rw [show f-X^H*lin g c = (v-X^H*lin u c)+((f-v)-X^H*(lin g c-lin u c)) by ring]
  apply (gn_add_le one_pos _ _).trans
  apply max_le ht
  apply (gn_sub one_pos _ _).trans
  rw [gn_mul one_pos,gn_pow one_pos,gn_X,one_pow,one_mul]
  exact (max_le h' (lin_diff g u c he hc h)).trans ha
end Multiplicity
