module

public import PivotClose

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p n B H : ℕ} [Fact p.Prime] {g : Fin (n+1) → (PadicComplex p)[X]}
  {f : (PadicComplex p)[X]} {c : Fin (n+1) → PadicComplex p}

theorem pick_unit (hg : ∀ i, gn 1 (g i) ≤ 1) (hc : ∀ i, ‖c i‖ ≤ 1)
    (hf : gn 1 f = 1) (he : gn 1 (f-lin g c) < 1) :
    gn 1 (lin g c) = 1 ∧ ∃ i, ‖c i‖ = 1 := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖c j‖)
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin (n+1))).Nonempty)
  have h : gn 1 (lin g c) ≤ ‖c i‖ := by
    rw [lin,← mul_one (gn _ _)]
    apply gn_sum_weight one_pos zero_le_one (norm_nonneg _)
    intro j hj
    rw [mul_one,gn_mul one_pos,gn_C]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hg j)).trans (hi j hj)
  have h' := gn_add_le one_pos (f-lin g c) (lin g c)
  rw [sub_add_cancel,hf] at h'
  have h1 := (le_max_iff.mp h').resolve_left he.not_ge
  exact ⟨(h.trans (hc i)).antisymm h1,i,(hc i).antisymm (h1.trans h)⟩

theorem choose_first (hg : ∀ i, gn 1 (g i) ≤ 1) (hd : ∀ i, (g i).natDegree ≤ B)
    (hc : ∀ i, ‖c i‖ ≤ 1) (hf : gn 1 f = 1) (he : gn 1 (f-lin g c) < 1)
    (z : (PadicComplex p)[X]) :
    ∃ u : Fin (n+1) → (PadicComplex p)[X], u 0 = lin g c ∧ gn 1 (u 0) = 1 ∧
      (∀ i, gn 1 (u i) ≤ 1) ∧ (∀ i, (u i).natDegree ≤ B) ∧
      gn 1 (initial u) = gn 1 (initial g) ∧
      gn 1 (initial (appendCol u z)) = gn 1 (initial (appendCol g z)) := by
  obtain ⟨hL,i,hi⟩ := pick_unit hg hc hf he
  let v := Function.update g i (lin g c)
  let σ := Equiv.swap (0:Fin (n+1)) i
  have h0 : (v ∘ σ) 0 = lin g c := by simp [v,σ]
  refine ⟨v ∘ σ,h0,by rw [h0,hL],?_,?_,?_,?_⟩
  · intro j
    by_cases h : σ j = i
    · simp [v,h,hL]
    simp [v,h,hg]
  · intro j
    by_cases h : σ j = i
    · simpa [v,h] using lin_deg hd c
    simp [v,h,hd]
  · rw [perm_norm,show v = Function.update g i (lin g c) from rfl,init_update,gn_mul one_pos,gn_C,hi,one_mul]
  rw [perm_aug_norm,show v = Function.update g i (lin g c) from rfl,init_aug_update,gn_mul one_pos,gn_C,hi,one_mul]

end Multiplicity
