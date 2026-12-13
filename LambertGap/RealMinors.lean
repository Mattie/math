module

public import LambertGap.RealFactorization
public import LambertGap.PositiveVandermonde

@[expose] public section

/-! Forced prefixes in the ordered minors of the real factorization. -/
namespace LambertGap

open Matrix
open scoped Matrix

theorem orderedIndex_le {n N : ℕ} (e : Fin n ↪o Fin N) (i : Fin n) :
    i.val ≤ (e i).val := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have h := Fin.val_strictMono (e.strictMono (Fin.castSucc_lt_succ (i := j)))
      simp only [Fin.val_castSucc] at ih
      simp only [Fin.val_succ]
      omega

/-- If an increasing selection contains the initial indices, it fixes them. -/
theorem orderedSelection_fixes_prefix {m r N : ℕ} (e : Fin (m+r) ↪o Fin (m+N))
    (hc : ∀ j : Fin m, Fin.castAdd N j ∈ Set.range e) (i : Fin m) :
    e (Fin.castAdd r i) = Fin.castAdd N i := by
  have hfix (k : ℕ) (hk : k < m) :
      e (Fin.castAdd r (⟨k,hk⟩ : Fin m)) = Fin.castAdd N (⟨k,hk⟩ : Fin m) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      obtain ⟨j, hj⟩ := hc ⟨k,hk⟩
      have hle := orderedIndex_le e j
      rw [hj] at hle
      change j.val ≤ k at hle
      by_cases h : j.val = k
      · have he : j = Fin.castAdd r (⟨k,hk⟩ : Fin m) := Fin.ext h
        simpa only [he] using hj
      · obtain ⟨v, hv⟩ := j
        have hvk : v < k := lt_of_le_of_ne hle h
        have hvm : v < m := hvk.trans hk
        have hj' := ih v hvk hvm
        change e ⟨v,hv⟩ = _ at hj'
        rw [hj] at hj'
        have hv' := congrArg Fin.val hj'
        change k = v at hv'
        omega
  exact hfix i.val i.isLt

theorem orderedSelection_fixes_initial {r N k : ℕ} (e : Fin r ↪o Fin N)
    (hc : ∀ j : Fin N, j.val < k → j ∈ Set.range e) (i : Fin r) (hi : i.val < k) :
    (e i).val = i.val := by
  have hfix (v : ℕ) (hv : v < k) (j : Fin r) (hj : j.val = v) : (e j).val = v := by
    induction v using Nat.strong_induction_on generalizing j with
    | h v ih =>
      have hvN : v < N := by
        have h₁ := orderedIndex_le e j
        have h₂ := (e j).isLt
        omega
      obtain ⟨i, hi⟩ := hc ⟨v,hvN⟩ hv
      have he : (e i).val = v := congrArg Fin.val hi
      have hle := orderedIndex_le e i
      by_cases hh : i.val = v
      · have hij : i = j := Fin.ext (hh.trans hj.symm)
        simpa only [hij] using he
      · have hl : i.val < v := by omega
        have hi' := ih i.val hl (hl.trans hv) i rfl
        omega
  exact hfix i.val hi i rfl

/-- The selected indices above the initial unit block, using one-based nodes. -/
def selectedNodes {m r N : ℕ} (e : Fin (m+r) ↪o Fin (m+N)) (i : Fin r) : ℕ :=
  (e (Fin.natAdd m i)).val - m + 1

def selectedTailIndex {m r N : ℕ} (e : Fin (m+r) ↪o Fin (m+N)) (i : Fin r) : Fin N :=
  ⟨(e (Fin.natAdd m i)).val-m, by
    have h := orderedIndex_le e (Fin.natAdd m i)
    change m+i.val ≤ (e (Fin.natAdd m i)).val at h
    have := (e (Fin.natAdd m i)).isLt
    omega⟩

theorem select_natAdd {m r N : ℕ} (e : Fin (m+r) ↪o Fin (m+N)) (i : Fin r) :
    e (Fin.natAdd m i) = Fin.natAdd m (selectedTailIndex e i) := by
  have h := orderedIndex_le e (Fin.natAdd m i)
  change m+i.val ≤ (e (Fin.natAdd m i)).val at h
  apply Fin.ext
  change (e (Fin.natAdd m i)).val = m+((e (Fin.natAdd m i)).val-m)
  omega

theorem le_selectedTailIndex {m r N : ℕ} (e : Fin (m+r) ↪o Fin (m+N)) (i : Fin r) :
    i.val ≤ (selectedTailIndex e i).val := by
  have h := orderedIndex_le e (Fin.natAdd m i)
  change m+i.val ≤ (e (Fin.natAdd m i)).val at h
  change i.val ≤ (e (Fin.natAdd m i)).val-m
  omega

theorem selectedNodes_strictMono {m r N : ℕ} (e : Fin (m+r) ↪o Fin (m+N)) :
    StrictMono (selectedNodes e) := by
  intro i j hij
  have h : (e (Fin.natAdd m i)).val < (e (Fin.natAdd m j)).val :=
    e.strictMono (by change m+i.val < m+j.val; exact Nat.add_lt_add_left hij m)
  have h₁ := orderedIndex_le e (Fin.natAdd m i)
  change m+i.val ≤ (e (Fin.natAdd m i)).val at h₁
  simp only [selectedNodes]
  omega

theorem selectedNodes_pos {m r N : ℕ} (e : Fin (m+r) ↪o Fin (m+N)) (i : Fin r) :
    0 < selectedNodes e i := by simp [selectedNodes]

/-- The left factor with its outer and intermediate index types in block order. -/
noncomputable def realOuter {m r N : ℕ} (q : ℝ) (s : Fin r → ℕ) :
    Matrix (Fin (m+r)) (Fin (m+N)) ℝ :=
  (fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 0
    (geometricEvaluation q s : Matrix (Fin r) (Fin N) ℝ)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

theorem det_realOuter_eq_zero_of_missing {m r N : ℕ} (q : ℝ) (s : Fin r → ℕ)
    (e : Fin (m+r) ↪o Fin (m+N))
    (j : Fin m) (hj : Fin.castAdd N j ∉ Set.range e) :
    ((realOuter q s).submatrix id e).det = 0 := by
  apply Matrix.det_eq_zero_of_row_eq_zero (Fin.castAdd r j)
  intro k
  rw [submatrix_apply, realOuter, submatrix_apply, id, finSumFinEquiv_symm_apply_castAdd]
  generalize h : finSumFinEquiv.symm (e k) = a
  cases a with
  | inl i =>
    have hne : j ≠ i := by
      intro hij
      subst i
      apply hj
      exact ⟨k, finSumFinEquiv.symm_apply_eq.mp h⟩
    simp [hne]
  | inr i => simp

theorem det_realOuter_of_prefix {m r N : ℕ} (q : ℝ) (s : Fin r → ℕ)
    (e : Fin (m+r) ↪o Fin (m+N)) (hc : ∀ j : Fin m, Fin.castAdd N j ∈ Set.range e) :
    ((realOuter q s).submatrix id e).det =
      (Matrix.of fun (i j : Fin r) => q^(s i * selectedNodes e j)).det := by
  have hp := orderedSelection_fixes_prefix e hc
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv]
  have he : ((realOuter q s).submatrix id e).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 0
        (Matrix.of fun (i j : Fin r) => q^(s i * selectedNodes e j)) := by
    ext i j
    simp only [submatrix_apply, realOuter, id, Equiv.symm_apply_apply]
    cases j with
    | inl j =>
      simp only [finSumFinEquiv_apply_left, hp, finSumFinEquiv_symm_apply_castAdd]
      cases i <;> rfl
    | inr j =>
      rw [finSumFinEquiv_apply_right, select_natAdd, finSumFinEquiv_symm_apply_natAdd]
      cases i <;> rfl
  rw [he, det_fromBlocks_zero₂₁, det_one, one_mul]

end LambertGap
