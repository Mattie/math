module

public import LambertGap.RealMiddle
public import LambertGap.OriginRectangular

@[expose] public section

/-! Ordered Cauchy–Binet expansion of the bordered real truncations. -/
namespace LambertGap

open Matrix
open scoped Matrix

noncomputable section

def realShapeCast (mR mC h : ℕ) : Fin (mR+(mC+h)) ≃o Fin (mC+(mR+h)) :=
  Fin.castOrderIso (by omega)

abbrev OrderedMinor (r N : ℕ) := {s : Finset (Fin N) // s.card = r}

def OrderedMinor.embedding {r N : ℕ} (s : OrderedMinor r N) : Fin r ↪o Fin N :=
  s.val.orderEmbOfFin s.property

def realMinorTerm {mR mC h N : ℕ} (q : ℝ) (hr : mR ≤ N) (hc : mC ≤ N)
    (s : Fin (mC+h) → ℕ) (t : Fin (mR+h) → ℕ)
    (eR : Fin (mR+(mC+h)) ↪o Fin (mR+N)) (eC : Fin (mC+(mR+h)) ↪o Fin (mC+N)) : ℝ :=
  ((realOuter q s).submatrix id eR).det *
  ((realMiddle q hr hc).submatrix (eR ∘ threeBlockIndex mR mC h)
    (eC ∘ threeBlockIndex mC mR h ∘ swapBorderBlocks mR mC h)).det *
  ((realOuter q t).submatrix id eC).det

/-- Use a common row and column cardinality without changing the order
of either selected subset. The column border permutation has one sign
for the entire sum. -/
theorem abs_truncatedBordered_eq_sum_minors {mR mC h N : ℕ} (p : ℝ)
    (s : Fin (mC+h) → ℕ) (t : Fin (mR+h) → ℕ) (hr : mR ≤ N) (hc : mC ≤ N)
    (e : Fin mR ⊕ Fin (mC+h) ≃ Fin (mR+(mC+h)))
    (f : Fin mC ⊕ Fin (mR+h) ≃ Fin (mR+(mC+h))) :
    |(Matrix.of fun i j => truncatedBorderedEntry p
      (Origin.signedLabels e s i) (Origin.signedLabels f t j) N).det| =
    |∑ d : OrderedMinor (mR+(mC+h)) (mC+N), ∑ c : OrderedMinor (mR+(mC+h)) (mR+N),
      realMinorTerm p⁻¹ hr hc s t c.embedding
        ((realShapeCast mR mC h).symm.toOrderEmbedding.trans d.embedding)| := by
  classical
  let u := realShapeCast mR mC h
  let lEq := threeBlockIndex mR mC h
  let rEq := (swapBorderBlocks mR mC h).trans (threeBlockIndex mC mR h) |>.trans u.toEquiv.symm
  let σ := lEq.symm.trans rEq
  let A : Matrix (Fin (mR+(mC+h))) (Fin (mR+N)) ℝ := realOuter p⁻¹ s
  let C := realMiddle p⁻¹ hr hc
  let B : Matrix (Fin (mC+N)) (Fin (mR+(mC+h))) ℝ :=
    (realOuter p⁻¹ t)ᵀ.submatrix id u
  let M := Matrix.of fun i j => truncatedBorderedEntry p
      (Origin.signedLabels e s i) (Origin.signedLabels f t j) N
  change |M.det| = _
  have hM : M.submatrix (finSumFinEquiv.symm.trans e)
      ((u.toEquiv.trans finSumFinEquiv.symm).trans f) = A*C*B := by
    let T := Matrix.of fun (i : Fin mR ⊕ Fin (mC+h)) (j : Fin mC ⊕ Fin (mR+h)) =>
      truncatedBorderedEntry p
      (Origin.signedLabels (Equiv.refl _) s i) (Origin.signedLabels (Equiv.refl _) t j) N
    have hMT : M.submatrix (finSumFinEquiv.symm.trans e)
        ((u.toEquiv.trans finSumFinEquiv.symm).trans f) =
        T.submatrix finSumFinEquiv.symm (u.toEquiv.trans finSumFinEquiv.symm) := by
      ext i j
      simp [M, T, Origin.signedLabels]
    rw [hMT]
    unfold T
    rw [truncatedBorderedMatrix_factor p s t hr hc]
    rw [Matrix.submatrix_mul _ _ _ finSumFinEquiv.symm _
      finSumFinEquiv.symm.bijective, Matrix.submatrix_mul _ _ _ finSumFinEquiv.symm _
      finSumFinEquiv.symm.bijective]
    change A*C*_ = A*C*B
    congr 1
    unfold B realOuter
    simp only [transpose_submatrix, fromBlocks_transpose, transpose_one, transpose_zero,
      submatrix_submatrix, Function.comp_id]
    rfl
  have hAbs := Matrix.abs_det_submatrix_equiv_equiv (finSumFinEquiv.symm.trans e)
    ((u.toEquiv.trans finSumFinEquiv.symm).trans f) M
  rw [hM] at hAbs
  rw [← hAbs, Origin.det_triple_eq_sum_ordered_minors,
    ← one_mul |∑ d : OrderedMinor (mR+(mC+h)) (mC+N), ∑ c : OrderedMinor (mR+(mC+h)) (mR+N),
      realMinorTerm p⁻¹ hr hc s t c.embedding (u.symm.toOrderEmbedding.trans d.embedding)|,
    ← abs_unit_intCast (α := ℝ) (Equiv.Perm.sign σ), ← abs_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  change OrderedMinor (mR+(mC+h)) (mR+N) at c
  change OrderedMinor (mR+(mC+h)) (mC+N) at d
  let eC := u.symm.toOrderEmbedding.trans d.embedding
  have hB : (B.submatrix d.embedding id).det =
      ((realOuter p⁻¹ t).submatrix id eC).det := by
    rw [← Matrix.det_transpose, ← Matrix.det_submatrix_equiv_self u.toEquiv.symm]
    congr 1
  have hC : ((C.submatrix c.embedding d.embedding).submatrix lEq rEq).det =
      (Equiv.Perm.sign σ : ℤ) * (C.submatrix c.embedding d.embedding).det := by
    rw [show rEq = lEq.trans σ by ext i; simp [σ]]
    change (((C.submatrix c.embedding d.embedding).submatrix id σ).submatrix lEq lEq).det = _
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_permute']
  have hmat : (C.submatrix c.embedding d.embedding).submatrix lEq rEq =
      C.submatrix (c.embedding ∘ threeBlockIndex mR mC h)
        (eC ∘ threeBlockIndex mC mR h ∘ swapBorderBlocks mR mC h) := rfl
  rw [hmat] at hC
  change (A.submatrix id c.embedding).det * (C.submatrix c.embedding d.embedding).det *
      (B.submatrix d.embedding id).det =
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * realMinorTerm p⁻¹ hr hc s t c.embedding eC
  rw [hB, realMinorTerm, ← show C = realMiddle p⁻¹ hr hc from rfl, hC]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;> simp [A, hσ]

end

end LambertGap
