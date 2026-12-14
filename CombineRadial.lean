module

public import MinorDecay

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p n : ℕ} [Fact p.Prime] {r : ℝ}

theorem radial_combo (hr : 0 < r) (hr1 : r ≤ 1)
    (g : Fin (n+1) → (PadicComplex p)[X]) (f : (PadicComplex p)[X])
    (c : Fin (n+1) → PadicComplex p) (hg : ∀ i, gn 1 (g i) ≤ 1)
    (hc : ∀ i, ‖c i‖ ≤ 1) (hz : gn 1 (lin g c) = 1) :
    gn r (initial (appendCol g f)) * r^tri (n+2) ≤ gn r (lin g c) * gn r f := by
  obtain ⟨_,i,hi⟩ := pick_unit hg hc hz (by rw [sub_self,gn_zero];norm_num)
  have e := radial_initial hr (appendCol (Function.update g i (lin g c)) f)
  rw [init_aug_update,gn_mul hr,gn_C,hi,one_mul,Fin.prod_univ_castSucc,append_high] at e
  apply e.trans
  apply mul_le_mul_of_nonneg_right _ (gn_nonneg hr _)
  simp only [append_low]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),Function.update_self]
  apply mul_le_of_le_one_left (gn_nonneg hr _)
  apply Finset.prod_le_one₀ (fun _ _ => gn_nonneg hr _)
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  exact (gn_shrink hr hr1 _).trans (hg _)
end Multiplicity
