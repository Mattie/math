module

public import LambertGap.RealMinors

@[expose] public section

/-! The two border unit blocks in a selected middle factor. -/
namespace LambertGap

open Matrix
open scoped Matrix

noncomputable section

def threeBlockIndex (a b h : ℕ) : Fin a ⊕ (Fin b ⊕ Fin h) ≃ Fin (a+(b+h)) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv

def swapBorderBlocks (a b h : ℕ) : Fin a ⊕ (Fin b ⊕ Fin h) ≃ Fin b ⊕ (Fin a ⊕ Fin h) :=
  { toFun := fun
      | .inl i => .inr (.inl i)
      | .inr (.inl j) => .inl j
      | .inr (.inr k) => .inr (.inr k)
    invFun := fun
      | .inl j => .inr (.inl j)
      | .inr (.inl i) => .inl i
      | .inr (.inr k) => .inr (.inr k)
    left_inv := by rintro (i | (j | k)) <;> rfl
    right_inv := by rintro (j | (i | k)) <;> rfl }

def realMiddle {mR mC N : ℕ} (q : ℝ) (hr : mR ≤ N) (hc : mC ≤ N) :
    Matrix (Fin (mR+N)) (Fin (mC+N)) ℝ :=
  (fromBlocks 0 (borderSelector hr)ᵀ (borderSelector hc) (geometricInteraction q N)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

theorem realMiddle_zero_of_missing_column_node {mR mC N : ℕ}
    (q : ℝ) (hr : mR ≤ N) (hc : mC ≤ N) (i : Fin (mR+N)) (j : Fin mC)
    (h : i ≠ Fin.natAdd mR (Fin.castLE hc j)) :
    realMiddle q hr hc i (Fin.castAdd N j) = 0 := by
  rw [realMiddle, submatrix_apply, finSumFinEquiv_symm_apply_castAdd]
  generalize he : finSumFinEquiv.symm i = a
  cases a with
  | inl k => simp
  | inr k =>
    have hn : k ≠ Fin.castLE hc j := by
      intro hh
      exact h (by rw [← finSumFinEquiv.apply_symm_apply i, he, hh]; rfl)
    simp [borderSelector, hn]

theorem realMiddle_zero_of_missing_row_node {mR mC N : ℕ}
    (q : ℝ) (hr : mR ≤ N) (hc : mC ≤ N) (i : Fin mR) (j : Fin (mC+N))
    (h : j ≠ Fin.natAdd mC (Fin.castLE hr i)) :
    realMiddle q hr hc (Fin.castAdd N i) j = 0 := by
  rw [realMiddle, submatrix_apply, finSumFinEquiv_symm_apply_castAdd]
  generalize he : finSumFinEquiv.symm j = a
  cases a with
  | inl k => simp
  | inr k =>
    have hn : k ≠ Fin.castLE hr i := by
      intro hh
      exact h (by rw [← finSumFinEquiv.apply_symm_apply j, he, hh]; rfl)
    simp [borderSelector, hn]

private theorem select_before_tail {m b h N : ℕ} (e : Fin (m+(b+h)) ↪o Fin (m+N))
    (hb : b ≤ N) (he : ∀ i, i.val < m+b → (e i).val = i.val) (i : Fin b) :
    selectedTailIndex e (Fin.castAdd h i) = Fin.castLE hb i := by
  have hi := he (Fin.natAdd m (Fin.castAdd h i)) (by
    change m+i.val < m+b
    exact Nat.add_lt_add_left i.isLt m)
  apply Fin.ext
  change (e (Fin.natAdd m (Fin.castAdd h i))).val-m = i.val
  change (e (Fin.natAdd m (Fin.castAdd h i))).val = m+i.val at hi
  omega

private theorem select_in_prefix {m b h N : ℕ} (e : Fin (m+(b+h)) ↪o Fin (m+N))
    (he : ∀ i, i.val < m+b → (e i).val = i.val) (i : Fin m) :
    e (Fin.castAdd (b+h) i) = Fin.castAdd N i :=
  Fin.ext (he _ (by change i.val < m+b; have := i.isLt; omega))

private theorem tail_ne_border {m b h N : ℕ} (e : Fin (m+(b+h)) ↪o Fin (m+N))
    (hb : b ≤ N) (i : Fin h) (j : Fin b) :
    selectedTailIndex e (Fin.natAdd b i) ≠ Fin.castLE hb j := by
  have hl := le_selectedTailIndex e (Fin.natAdd b i)
  change b+i.val ≤ (selectedTailIndex e (Fin.natAdd b i)).val at hl
  intro hj
  rw [hj] at hl
  change b+i.val ≤ j.val at hl
  have := j.isLt
  omega

private def selectedMiddle {mR mC h N : ℕ} (q : ℝ) (hr : mR ≤ N) (hc : mC ≤ N)
    (eR : Fin (mR+(mC+h)) ↪o Fin (mR+N)) (eC : Fin (mC+(mR+h)) ↪o Fin (mC+N)) :
    Matrix (Fin mR ⊕ (Fin mC ⊕ Fin h)) (Fin mR ⊕ (Fin mC ⊕ Fin h)) ℝ :=
  (realMiddle q hr hc).submatrix (eR ∘ threeBlockIndex mR mC h)
    (eC ∘ threeBlockIndex mC mR h ∘ swapBorderBlocks mR mC h)

/-- Reorder the two column prefixes and remove the two unit border blocks.
The remaining determinant is the geometric interaction on the selected tails. -/
theorem det_selected_middle {mR mC h N : ℕ} (q : ℝ) (hr : mR ≤ N) (hc : mC ≤ N)
    (eR : Fin (mR+(mC+h)) ↪o Fin (mR+N)) (eC : Fin (mC+(mR+h)) ↪o Fin (mC+N))
    (hR : ∀ i, i.val < mR+mC → (eR i).val = i.val)
    (hC : ∀ i, i.val < mC+mR → (eC i).val = i.val) :
    ((realMiddle q hr hc).submatrix (eR ∘ threeBlockIndex mR mC h)
      (eC ∘ threeBlockIndex mC mR h ∘ swapBorderBlocks mR mC h)).det =
    (Matrix.of fun (i j : Fin h) =>
      q^(selectedNodes eR (Fin.natAdd mC i) * selectedNodes eC (Fin.natAdd mR j))).det := by
  let M := selectedMiddle q hr hc eR eC
  let B := M.submatrix Sum.inr Sum.inl
  let A := (M.submatrix Sum.inr Sum.inr).submatrix Sum.inl Sum.inr
  let K := Matrix.of fun (i j : Fin h) =>
    q^(selectedNodes eR (Fin.natAdd mC i) * selectedNodes eC (Fin.natAdd mR j))
  change M.det = K.det
  have hf : M = fromBlocks 1 0 B (fromBlocks 1 A 0 K) := by
    have rowPrefix := select_in_prefix eR hR
    have colPrefix := select_in_prefix eC hC
    have rowBeforeTail := select_before_tail eR hc hR
    have colBeforeTail := select_before_tail eC hr hC
    have rowTail := tail_ne_border eR hc
    have colTail := tail_ne_border eC hr
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j)
    all_goals
      first
      | rfl
      | simp [M, selectedMiddle, realMiddle, threeBlockIndex, swapBorderBlocks, select_natAdd,
          borderSelector, Matrix.one_apply, K, geometricInteraction, selectedNodes, *]
    all_goals
      first
      | congr 1
        exact propext eq_comm
      | congr 1
        exact Nat.mul_comm _ _
  rw [hf, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, det_one, one_mul, one_mul]

end

end LambertGap
