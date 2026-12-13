module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

namespace LambertGap.Origin

noncomputable section

open scoped BigOperators Classical

variable {ι κ R : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [CommRing R]

local notation "ε " σ:arg => ((Equiv.Perm.sign σ : ℤ) : R)

private def assignmentTerm (A : Matrix ι κ R) (B : Matrix κ ι R) (p : ι → κ) : R :=
  (A.submatrix id p).det * ∏ i, B (p i) i

private def injectiveAssignments : Finset (ι → κ) :=
  Finset.univ.filter Function.Injective

private theorem det_mul_eq_sum_assignments (A : Matrix ι κ R) (B : Matrix κ ι R) :
    (A * B).det = ∑ p : ι → κ, assignmentTerm A B p := by
  calc
    (A * B).det = ∑ p : ι → κ, ∑ σ : Equiv.Perm ι,
        ε σ * ∏ i, A (σ i) (p i) * B (p i) i := by
      simp only [Matrix.det_apply', Matrix.mul_apply, Finset.prod_univ_sum,
        Finset.mul_sum, Fintype.piFinset_univ]
      rw [Finset.sum_comm]
    _ = ∑ p : ι → κ, assignmentTerm A B p := by
      apply Finset.sum_congr rfl
      intro p _
      rw [assignmentTerm, Matrix.det_apply', Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro σ _
      rw [Finset.prod_mul_distrib, mul_assoc]
      rfl

private theorem det_mul_eq_sum_injective_assignments (A : Matrix ι κ R) (B : Matrix κ ι R) :
    (A * B).det = ∑ p ∈ injectiveAssignments, assignmentTerm A B p := by
  rw [det_mul_eq_sum_assignments]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro p _ hp
  have hnot : ¬ Function.Injective p := fun hi => hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  rw [Function.Injective] at hnot
  push Not at hnot
  obtain ⟨i, j, hij, hne⟩ := hnot
  have hdet : (A.submatrix id p).det = 0 :=
    Matrix.det_zero_of_column_eq hne (fun k => congrArg (A k) hij)
  rw [assignmentTerm, hdet, zero_mul]

omit [Fintype κ] [DecidableEq ι] in
private theorem exists_perm_of_range_eq (e : ι ↪ κ) {p : ι → κ}
    (hp : Function.Injective p) (heq : Set.range p = Set.range e) :
    ∃ σ : Equiv.Perm ι, (e : ι → κ) ∘ σ = p := by
  have h (i : ι) : ∃ j, e j = p i := by
    change p i ∈ Set.range e
    rw [← heq]
    exact Set.mem_range_self i
  choose q hq using h
  have hqinj : Function.Injective q := by
    intro i j hij
    exact hp ((hq i).symm.trans ((congrArg e hij).trans (hq j)))
  exact ⟨Equiv.ofBijective q (Finite.injective_iff_bijective.mp hqinj), funext hq⟩

-- The assignments with a fixed range are the permutations of any one embedding onto it.
private theorem sum_range_fiber (A : Matrix ι κ R) (B : Matrix κ ι R) (e : ι ↪ κ) :
    ∑ p ∈ injectiveAssignments.filter (fun p => Set.range p = Set.range e), assignmentTerm A B p =
      (A.submatrix id e).det * (B.submatrix e id).det := by
  rw [Matrix.det_apply' (B.submatrix e id), Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun σ _ => (e : ι → κ) ∘ σ) ?_ ?_ ?_ ?_
  · intro σ _
    simp only [injectiveAssignments, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨e.injective.comp σ.injective, ?_⟩
    ext k
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨σ i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨σ.symm i, by simp⟩
  · intro σ _ τ _ h
    exact Equiv.ext (fun i => e.injective (congrFun h i))
  · intro p hp
    obtain ⟨hp, hrange⟩ := Finset.mem_filter.mp hp
    obtain ⟨σ, hσ⟩ := exists_perm_of_range_eq e (Finset.mem_filter.mp hp).2 hrange
    exact ⟨σ, Finset.mem_univ _, hσ⟩
  · intro σ _
    change (A.submatrix id e).det * (ε σ * ∏ i, B (e (σ i)) i) =
      ((A.submatrix id e).submatrix id σ).det * ∏ i, B (e (σ i)) i
    rw [Matrix.det_permute']
    ac_rfl

/-- If every product of paired minors lies in an additive submonoid, then the
determinant of the rectangular matrix product lies in it. -/
theorem det_mul_mem_of_minors_mem (S : AddSubmonoid R) (A : Matrix ι κ R) (B : Matrix κ ι R)
    (h : ∀ e : ι ↪ κ, (A.submatrix id e).det * (B.submatrix e id).det ∈ S) :
    (A * B).det ∈ S := by
  rw [det_mul_eq_sum_injective_assignments,
    ← Finset.sum_fiberwise injectiveAssignments (fun p : ι → κ => Set.range p) (assignmentTerm A B)]
  apply S.sum_mem
  intro s _
  by_cases hs : ∃ e : ι ↪ κ, Set.range e = s
  · obtain ⟨e, rfl⟩ := hs
    rw [sum_range_fiber]
    exact h e
  · have hz : ∑ p ∈ injectiveAssignments.filter (fun p => Set.range p = s), assignmentTerm A B p = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      obtain ⟨hp, hrange⟩ := Finset.mem_filter.mp hp
      exact (hs ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, hrange⟩).elim
    rw [hz]
    exact S.zero_mem

/-- If a common divisor divides every product of paired minors, it divides the
determinant of the rectangular matrix product. -/
theorem dvd_det_mul_of_dvd_minors (A : Matrix ι κ R) (B : Matrix κ ι R) {D : R}
    (h : ∀ e : ι ↪ κ, D ∣ (A.submatrix id e).det * (B.submatrix e id).det) :
    D ∣ (A * B).det :=
  det_mul_mem_of_minors_mem
    { carrier := {x | D ∣ x}, zero_mem' := dvd_zero D, add_mem' := fun ha hb => dvd_add ha hb }
    A B h

/-- Cauchy–Binet with each intermediate subset in increasing order. -/
theorem det_mul_eq_sum_ordered_minors [LinearOrder κ] {n : ℕ}
    (A : Matrix (Fin n) κ R) (B : Matrix κ (Fin n) R) :
    (A * B).det = ∑ s : {s : Finset κ // s.card = n},
      (A.submatrix id (s.val.orderEmbOfFin s.property)).det *
        (B.submatrix (s.val.orderEmbOfFin s.property) id).det := by
  let _ : DecidableEq κ := Classical.decEq κ
  let t : Finset (Set κ) := Finset.univ.filter (fun s : Set κ => s.toFinset.card = n)
  let term := fun s : Set κ => ∑ p ∈ injectiveAssignments.filter
    (fun p : Fin n → κ => Set.range p = s), assignmentTerm A B p
  rw [det_mul_eq_sum_injective_assignments,
    ← Finset.sum_fiberwise injectiveAssignments (fun p : Fin n → κ => Set.range p)
      (assignmentTerm A B)]
  change (∑ s : Set κ, term s) = _
  have hsupport : (∑ s ∈ t, term s) = ∑ s : Set κ, term s := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro s _ hs
    apply Finset.sum_eq_zero
    intro p hp
    have hf := (Finset.mem_filter.mp hp).2
    have hi := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hrange : (Set.range p).toFinset = Finset.univ.image p := by
      ext k
      simp
    have hRangeCard : (Set.range p).toFinset.card = n :=
      (congrArg Finset.card hrange).trans (by
        rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin])
    have hcard : s.toFinset.card = n := by simpa only [hf] using hRangeCard
    exact (hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard⟩)).elim
  rw [← hsupport]
  refine Finset.sum_bij (fun s hs =>
    (⟨s.toFinset, (Finset.mem_filter.mp hs).2⟩ : {s : Finset κ // s.card = n})) ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro s _ t' _ hst
    have he := congrArg Subtype.val hst
    simpa only [Set.coe_toFinset] using congrArg (fun s : Finset κ => (s : Set κ)) he
  · intro s _
    refine ⟨(s.val : Set κ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simpa using s.property
    · apply Subtype.ext
      simp
  · intro s hs
    let e := s.toFinset.orderEmbOfFin (Finset.mem_filter.mp hs).2
    have he : Set.range (e.toEmbedding : Fin n → κ) = s := by
      change Set.range (s.toFinset.orderEmbOfFin _) = s
      rw [Finset.range_orderEmbOfFin, Set.coe_toFinset]
    change term s = (A.submatrix id e).det * (B.submatrix e id).det
    have hterm := sum_range_fiber A B e.toEmbedding
    rw [he] at hterm
    exact hterm

/-- Apply Cauchy–Binet on each side of the middle factor. -/
theorem det_triple_eq_sum_ordered_minors {η : Type*} [Fintype η] [LinearOrder κ] [LinearOrder η]
    {n : ℕ} (A : Matrix (Fin n) κ R) (C : Matrix κ η R) (B : Matrix η (Fin n) R) :
    (A * C * B).det =
      ∑ t : {t : Finset η // t.card = n}, ∑ s : {s : Finset κ // s.card = n},
        (A.submatrix id (s.val.orderEmbOfFin s.property)).det *
          (C.submatrix (s.val.orderEmbOfFin s.property) (t.val.orderEmbOfFin t.property)).det *
          (B.submatrix (t.val.orderEmbOfFin t.property) id).det := by
  rw [det_mul_eq_sum_ordered_minors]
  apply Finset.sum_congr rfl
  intro t _
  rw [Matrix.submatrix_mul A C id id _ Function.bijective_id, Matrix.submatrix_id_id,
    det_mul_eq_sum_ordered_minors, Finset.sum_mul]
  rfl

end

end LambertGap.Origin
