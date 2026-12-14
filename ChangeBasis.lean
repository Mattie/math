module

public import Large

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p n : ℕ} [Fact p.Prime]

noncomputable def lin (g : Fin n → (PadicComplex p)[X]) (c : Fin n → PadicComplex p) :=
  ∑ j, C (c j) * g j

theorem init_update (g : Fin n → (PadicComplex p)[X]) (c : Fin n → PadicComplex p) (t : Fin n) :
    initial (Function.update g t (lin g c)) = C (c t) * initial g := by
  let M := Matrix.of fun i j : Fin n => (derivative^[i.val]) (g j)
  have e : Matrix.of (fun i j : Fin n => (derivative^[i.val]) (Function.update g t (lin g c) j)) =
      M.updateCol t (fun i => ∑ j, C (c j) • M i j) := by
    ext i j : 1
    by_cases h : j = t
    · subst j
      simp [M,lin,iterate_derivative_sum,iterate_derivative_C_mul,smul_eq_mul]
    simp [M, h]
  rw [ordinary_init,ordinary_init,e,Matrix.det_updateCol_sum M t (fun i => C (c i)),smul_eq_mul]

theorem init_aug_update (g : Fin n → (PadicComplex p)[X]) (f : (PadicComplex p)[X])
    (c : Fin n → PadicComplex p) (t : Fin n) :
    initial (appendCol (Function.update g t (lin g c)) f) =
      C (c t) * initial (appendCol g f) := by
  have e : appendCol (Function.update g t (lin g c)) f =
      Function.update (appendCol g f) t.castSucc (lin (appendCol g f) (appendCol c 0)) := by
    funext i
    cases i using Fin.lastCases with
    | last => simp [(Fin.castSucc_lt_last t).ne']
    | cast i =>
      by_cases h : i = t
      · subst i; simp [lin,Fin.sum_univ_castSucc]
      simp [h]
  rw [e, init_update,append_low]

theorem perm_le (g : Fin n → (PadicComplex p)[X]) (σ : Equiv.Perm (Fin n)) :
    gn 1 (initial (g ∘ σ)) ≤ gn 1 (initial g) := by
  let M := Matrix.of fun i j : Fin n => (derivative^[i.val]) (g j)
  rw [ordinary_init,ordinary_init]
  change gn 1 (M.submatrix id σ).det ≤ gn 1 M.det
  rw [Matrix.det_permute',gn_mul one_pos]
  exact mul_le_of_le_one_left (gn_nonneg one_pos _) (gn_int _)

theorem perm_norm (g : Fin n → (PadicComplex p)[X]) (σ : Equiv.Perm (Fin n)) :
    gn 1 (initial (g ∘ σ)) = gn 1 (initial g) :=
  le_antisymm (perm_le g σ) (by simpa [Function.comp_def] using perm_le (g ∘ σ) σ.symm)

theorem perm_aug_norm (g : Fin n → (PadicComplex p)[X]) (f : (PadicComplex p)[X])
    (i j : Fin n) :
    gn 1 (initial (appendCol (g ∘ Equiv.swap i j) f)) = gn 1 (initial (appendCol g f)) := by
  have e : appendCol (g ∘ Equiv.swap i j) f = appendCol g f ∘ Equiv.swap i.castSucc j.castSucc := by
    funext a
    cases a using Fin.lastCases with
    | last => simp [Equiv.swap_apply_def,(Fin.castSucc_lt_last i).ne',(Fin.castSucc_lt_last j).ne']
    | cast a =>
      by_cases h : a = i
      · subst a; simp
      by_cases h' : a = j
      · subst a; simp
      simp [Equiv.swap_apply_def,h,h']
  rw [e,perm_norm]
end Multiplicity
