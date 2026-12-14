module

public import Normalized

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p n : ℕ} [Fact p.Prime]

theorem exists_low_minor (g : Fin n → (PadicComplex p)[X]) (f : (PadicComplex p)[X])
    (hw : initial (appendCol g f) ≠ 0) : ∃ J, minor g J ≠ 0 := by
  by_contra! h
  let F := appendCol g f
  let B := Finset.univ.sup (fun i => (F i).natDegree)
  apply (gn_pos one_pos hw).not_ge
  apply initial_le_minors F (B := B) (fun i => Finset.le_sup
    (f := fun i => (F i).natDegree) (Finset.mem_univ i)) le_rfl
  intro J _
  let M := Matrix.of fun i j => (F j).coeff (J i)
  have hm (i : Fin (n+1)) : (M.submatrix i.succAbove (Fin.last n).succAbove).det = 0 := by
    rw [← h (J ∘ i.succAbove)]
    simp [M,minor,Matrix.submatrix, F]
  change ‖M.det‖ ≤ 0
  rw [Matrix.det_succ_column M (Fin.last n)]
  simp only [hm,mul_zero,Finset.sum_const_zero,norm_zero,le_refl]

theorem maximum_minor (g : Fin n → (PadicComplex p)[X]) (f : (PadicComplex p)[X])
    (hw : initial (appendCol g f) ≠ 0) :
    ∃ J, minor g J ≠ 0 ∧ ∀ I, ‖minor g I‖ ≤ ‖minor g J‖ := by
  let B := Finset.univ.sup (fun i => (g i).natDegree)
  let U := fun J : Fin n → Fin (B+1) => fun i => (J i).val
  obtain ⟨J,_,hJ⟩ := Finset.exists_max_image Finset.univ (fun J => ‖minor g (U J)‖)
    Finset.univ_nonempty
  have hb (I : Fin n → ℕ) : ‖minor g I‖ ≤ ‖minor g (U J)‖ := by
    by_cases hi : ∀ i, I i ≤ B
    · exact hJ (fun i => ⟨I i,Nat.lt_succ_of_le (hi i)⟩) (Finset.mem_univ _)
    push Not at hi
    obtain ⟨i,hi⟩ := hi
    have he (j : Fin n) : (g j).coeff (I i) = 0 := coeff_eq_zero_of_natDegree_lt
      ((Finset.le_sup (f := fun j => (g j).natDegree) (Finset.mem_univ j)).trans_lt hi)
    rw [minor,Matrix.det_eq_zero_of_row_eq_zero i (by intro j;exact he j),norm_zero]
    exact norm_nonneg _
  obtain ⟨I,hI⟩ := exists_low_minor g f hw
  exact ⟨U J,norm_pos_iff.mp ((norm_pos_iff.mpr hI).trans_le (hb I)),hb⟩
end Multiplicity
