module

public import IndexNorm
public import IndexGolden
public import CauchyBinet
public import ThinGolden

@[expose] public section

/- Direct determinant replacement for the Euclidean lattice comparison.
Only one full minor is needed. -/
set_option autoImplicit false
noncomputable section
open Function Matrix OAI.Problem336.CauchyBinet
namespace FibonacciSpacing

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]

def selected {R : Type*} (A : Matrix ι κ R) (p : ι ↪ κ) : Matrix ι ι R :=
  A.submatrix id p

theorem exists_selected {K : Type*} [Field K] (A : Matrix ι κ K) (h : Surjective A.mulVec) :
    ∃ p : ι ↪ κ, (selected A p).det ≠ 0 := by
  classical
  obtain ⟨B,hB⟩ := mulVec_surjective_iff_exists_right_inverse.mp h
  have hh := det_mul_eq_sum_minors A B
  rw [hB,det_one] at hh
  obtain ⟨s,_,hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hh.symm.trans_ne one_ne_zero)
  let e := (columnIndexEquiv s).symm
  let p : ι ↪ κ := ⟨fun i => (e i).val,fun _ _ he => e.injective (Subtype.ext he)⟩
  have he : selected A p = (columnMinor A s).submatrix e e := by
    ext i j
    simp [selected,p,e,columnMinor]
    rfl
  exact ⟨p,by rw [he,det_submatrix_equiv_self]; exact left_ne_zero_of_mul hs⟩

theorem index_square {R : Type*} [CommRing R] [IsDomain R] [Module.Free ℤ R]
    [Module.Finite ℤ R] (M : Matrix ι ι R) (hd : M.det ≠ 0) :
    M.mulVecLin.toAddMonoidHom.range.index = (Algebra.norm ℤ M.det).natAbs := by
  let f := M.mulVecLin.restrictScalars ℤ
  let N := LinearMap.range f
  let e : (ι → R) ≃ₗ[ℤ] N := LinearEquiv.ofInjective f (mulVec_injective_of_det_ne_zero hd)
  have h := Submodule.natAbs_det_equiv N e.toAddEquiv
  change (LinearMap.det (M.mulVecLin.restrictScalars ℤ)).natAbs =
    M.mulVecLin.toAddMonoidHom.range.index at h
  rw [LinearMap.det_restrictScalars,det_mulVecLin] at h
  exact h.symm

omit [DecidableEq ι] in
theorem selected_range {R : Type*} [CommRing R] (A : Matrix ι κ R) (p : ι ↪ κ) :
    (selected A p).mulVecLin.toAddMonoidHom.range ≤ A.mulVecLin.toAddMonoidHom.range := by
  classical
  rintro _ ⟨x,rfl⟩
  let y : κ → R := Function.extend p x 0
  refine ⟨y,?_⟩
  change A.mulVec y = (selected A p).mulVec x
  ext i
  change ∑ j, A i j * y j = ∑ j, A i (p j) * x j
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image p)) (f := fun j => A i j * y j)]
  · rw [Finset.sum_image p.injective.injOn]
    exact Finset.sum_congr rfl (fun j _ => by rw [show y (p j) = x j from p.injective.extend_apply _ _ _])
  · intro j _ h
    have hn : ¬ ∃ a, p a = j := by simpa using h
    simp [y,hn]

theorem selected_index_dvd {R : Type*} [CommRing R] [IsDomain R] [Module.Free ℤ R]
    [Module.Finite ℤ R] (A : Matrix ι κ R) {p : ι ↪ κ} (hd : (selected A p).det ≠ 0) :
    A.mulVecLin.toAddMonoidHom.range.index ∣ (Algebra.norm ℤ (selected A p).det).natAbs := by
  rw [← index_square _ hd]
  exact AddSubgroup.index_dvd_of_le (selected_range A p)

end FibonacciSpacing
