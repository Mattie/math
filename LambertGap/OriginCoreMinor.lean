module

public import LambertGap.OriginCoreFactorization
public import LambertGap.OriginOrder
public import LambertGap.OriginSelectedCuts
public import LambertGap.OriginTriangular
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-! In a core right-factor minor, direct rows force their corresponding targets. -/

namespace LambertGap.Origin

open scoped BigOperators Classical

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}

/-- The selected direct rows can be aligned with their forced columns by a
permutation of the full set of column labels. -/
theorem exists_alignDirect (e : ι ↪ ι ⊕ Fin L) :
    ∃ σ : Equiv.Perm ι, ∀ i a, e i = .inl a → σ i = a := by
  let occupied (a : ι) : Prop := ∃ i, e i = .inl a
  let f (i : {i // isDirect e i}) : {a // occupied a} :=
    ⟨i.property.choose, ⟨i.val, i.property.choose_spec⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      have hv := congrArg Subtype.val hij
      apply Subtype.ext
      apply e.injective
      exact i.property.choose_spec.trans ((congrArg Sum.inl hv).trans j.property.choose_spec.symm)
    · intro a
      obtain ⟨i, hi⟩ := a.property
      let j : {i // isDirect e i} := ⟨i, ⟨a.val, hi⟩⟩
      refine ⟨j, Subtype.ext ?_⟩
      exact Sum.inl.inj (j.property.choose_spec.symm.trans hi)
  let g := Equiv.ofBijective f hf
  refine ⟨g.extendSubtype, ?_⟩
  intro i a hi
  let j : {i // isDirect e i} := ⟨i, ⟨a, hi⟩⟩
  rw [Equiv.extendSubtype_apply_of_mem g i j.property]
  change j.property.choose = a
  exact Sum.inl.inj (j.property.choose_spec.symm.trans hi)

/-- Identity rows can be removed together with the corresponding columns. -/
theorem det_eq_compl_of_identity_rows {R : Type*} [CommRing R]
    (M : Matrix ι ι R) (p : ι → Prop)
    (h : ∀ i, p i → ∀ j, M i j = if i = j then 1 else 0) :
    M.det = (M.submatrix (Subtype.val : {i // ¬p i} → ι) Subtype.val).det := by
  let r := Equiv.sumCompl p
  let D : Matrix {i // ¬p i} {i // ¬p i} R := M.submatrix Subtype.val Subtype.val
  have hM : M.submatrix r r =
      Matrix.fromBlocks (1 : Matrix {i // p i} {i // p i} R) 0
        (M.submatrix Subtype.val Subtype.val) D := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [Matrix.submatrix_apply, r, h _ i.property, Matrix.one_apply, Subtype.ext_iff]
    · have hij : i.val ≠ j.val := fun he => j.property (he ▸ i.property)
      simp [Matrix.submatrix_apply, r, h _ i.property, hij]
    · rfl
    · rfl
  rw [← Matrix.det_submatrix_equiv_self r M, hM, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, one_mul]

variable {K : Type*} [Field K]

private theorem orderTop_det_permute_cols (M : Matrix ι ι (RatFunc K)) (σ : Equiv.Perm ι) :
    (RootLocal.rationalAtRoot 0 (M.submatrix id σ).det).orderTop =
      (RootLocal.rationalAtRoot 0 M.det).orderTop := by
  rw [Matrix.det_permute', map_mul, map_intCast, orderTop_mul_integer_sign]

/-- Removing the forced direct rows from a right-factor minor leaves the
triangular minor on the remaining sources and targets. -/
theorem orderTop_coreRight_minor (t : ι → ℕ) (e : ι ↪ ι ⊕ Fin L)
    (σ : Equiv.Perm ι) (hσ : ∀ i a, e i = .inl a → σ i = a) (H : ℕ) :
    ((pathCost (intermediateSource e) (fun i => t (σ i.val)) H : ℤ) : WithTop ℤ) ≤
      (RootLocal.rationalAtRoot (0 : K) ((coreRight K t L).submatrix e id).det).orderTop := by
  let M := (coreRight K t L).submatrix e id
  let M' := M.submatrix id σ
  have hM' : ∀ i, isDirect e i → ∀ j, M' i j = if i = j then 1 else 0 := by
    intro i hi j
    obtain ⟨a, ha⟩ := hi
    have heq : (a = σ j) ↔ i = j := by rw [← hσ i a ha, σ.injective.eq_iff]
    simp [M', M, Matrix.submatrix_apply, coreRight, ha, heq]
  have hdet := det_eq_compl_of_identity_rows M' (isDirect e) hM'
  have htri : M'.submatrix (Subtype.val : {i // ¬isDirect e i} → ι) Subtype.val =
      triangularRational K (intermediateSource e) (fun i => t (σ i.val)) := by
    apply Matrix.ext
    intro i j
    cases he : e i.val with
    | inl a => exact (i.property ⟨a, he⟩).elim
    | inr z =>
      simp [M', M, Matrix.submatrix_apply, triangularRational, coreRight,
        intermediateSource, he]
  rw [← orderTop_det_permute_cols M σ]
  change _ ≤ (RootLocal.rationalAtRoot 0 M'.det).orderTop
  rw [hdet, htri]
  exact orderTop_det_triangularRational _ _ H

end

end LambertGap.Origin
