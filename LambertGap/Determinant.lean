module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The fixed-gap bordered determinant, indexed by the multiples `h = 1000n`. -/

open scoped BigOperators

namespace LambertGap

/-- Height of the core minor at level `n`. -/
def height (n : ℕ) : ℕ := 1000 * n

/-- Number of negative indices on each axis. -/
def borderWidth (n : ℕ) : ℕ := 70 * n

/-- Number of rows and columns, with the two borders included. -/
def matrixSize (n : ℕ) : ℕ := height n + 2 * borderWidth n

/-- Choose the indices `-70n, …, -1`, then the nonnegative indices below `n`,
then the rest of the nonnegative indices with a gap of length `16n`. -/
def selectedIndex (n : ℕ) (i : Fin (matrixSize n)) : ℤ :=
  if i.val < borderWidth n then (i.val : ℤ) - (borderWidth n : ℤ)
  else
    let j := i.val - borderWidth n
    (j + if j < n then 0 else 16 * n : ℕ)

theorem selectedIndex_neg_iff (n : ℕ) (i : Fin (matrixSize n)) :
    selectedIndex n i < 0 ↔ i.val < borderWidth n := by
  unfold selectedIndex
  split
  · omega
  · dsimp only
    omega

variable {K : Type*} [Field K]

/-- The rectangular-tail entry, with a free parameter `Y`. -/
def coreEntry (p Y : K) (s t : ℕ) : K :=
  p ^ (s * t) * (Y + ∑ l ∈ Finset.range s, 1 / (1 - p ^ (l + 1))) +
    ∑ j ∈ Finset.range t, p ^ (s * j) / (1 - p ^ (t - j))

/-- Place geometric entries on the two negative borders and zero at their intersection. -/
def borderedEntry (p Y : K) (s t : ℤ) : K :=
  if s < 0 then
    if t < 0 then 0 else p ^ (s * t)
  else
    if t < 0 then p ^ (s * t) else coreEntry p Y s.toNat t.toNat

/-- Scaling the core only leaves the two geometric borders and zero corner in place. -/
def scaledCoreEntry (p Y scale : K) (s t : ℤ) : K :=
  if 0 ≤ s ∧ 0 ≤ t then scale * coreEntry p Y s.toNat t.toNat
  else borderedEntry p Y s t

/-- The part containing the scaled diagonal factor and the negative rows. -/
def firstPoleBlock (p Y scale : K) (s t : ℤ) : K :=
  if t < 0 then 0 else
    if s < 0 then p ^ (s * t) else
      (scale * (Y + ∑ l ∈ Finset.range s.toNat, 1 / (1 - p ^ (l + 1)))) *
        p ^ (s.toNat * t.toNat)

/-- The part containing the triangular convolution and the negative columns. -/
def secondPoleBlock (p scale : K) (s t : ℤ) : K :=
  if s < 0 then 0 else
    if t < 0 then p ^ (s * t) else
      ∑ j ∈ Finset.range t.toNat, p ^ (s.toNat * j) * (scale / (1 - p ^ (t.toNat - j)))

/-- Entrywise form of the two-block expansion at a prospective pole. -/
theorem scaledCoreEntry_eq_add (p Y scale : K) (s t : ℤ) :
    scaledCoreEntry p Y scale s t = firstPoleBlock p Y scale s t + secondPoleBlock p scale s t := by
  by_cases hs : s < 0
  · by_cases ht : t < 0 <;>
      simp [scaledCoreEntry, borderedEntry, firstPoleBlock, secondPoleBlock, hs, ht,
        not_le_of_gt hs]
  · by_cases ht : t < 0
    · simp [scaledCoreEntry, borderedEntry, firstPoleBlock, secondPoleBlock, hs, ht,
        not_le_of_gt ht]
    · simp only [scaledCoreEntry, firstPoleBlock, secondPoleBlock, coreEntry, le_of_not_gt hs,
        le_of_not_gt ht, and_self, ite_true, hs, ht, ite_false]
      rw [mul_add, Finset.mul_sum]
      congr 1
      · ac_rfl
      · apply Finset.sum_congr rfl
        intro j _
        simp only [div_eq_mul_inv]
        ring

noncomputable section

def borderedMatrix (n : ℕ) (p Y : K) : Matrix (Fin (matrixSize n)) (Fin (matrixSize n)) K :=
  fun i j => borderedEntry p Y (selectedIndex n i) (selectedIndex n j)

def gapDeterminant (n : ℕ) (p Y : K) : K := (borderedMatrix n p Y).det

/-- A zero corner fixes the number of core entries in each nonzero determinant
term, even when the two border sizes differ. -/
theorem det_scale_off_borders {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K) (rows cols : Finset ι) (scale : K)
    (hzero : ∀ i ∈ rows, ∀ j ∈ cols, M i j = 0) :
    (Matrix.of fun i j => (if i ∈ rows ∨ j ∈ cols then 1 else scale) * M i j).det =
      scale ^ (Fintype.card ι - (rows.card + cols.card)) * M.det := by
  classical
  rw [Matrix.det_apply', Matrix.det_apply', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  let rowBorder := rows.map σ.symm.toEmbedding
  have hrow (i : ι) : i ∈ rowBorder ↔ σ i ∈ rows := by simp [rowBorder]
  by_cases hdis : Disjoint rowBorder cols
  · let core := (rowBorder ∪ cols)ᶜ
    have hcard : core.card = Fintype.card ι - (rows.card + cols.card) := by
      change ((rowBorder ∪ cols)ᶜ).card = _
      rw [Finset.card_compl, Finset.card_union_of_disjoint hdis]
      simp [rowBorder]
    have hentry : ∀ i : ι, (if σ i ∈ rows ∨ i ∈ cols then (1 : K) else scale) =
        if i ∈ core then scale else 1 := by
      intro i
      have hi : i ∈ core ↔ ¬(σ i ∈ rows ∨ i ∈ cols) := by
        simp only [core, Finset.mem_compl, Finset.mem_union, hrow]
      simp only [hi, ite_not]
    simp only [Matrix.of_apply, hentry, Finset.prod_mul_distrib, Finset.prod_ite_mem_eq,
      Finset.prod_const, hcard, mul_left_comm]
  · obtain ⟨i, hi₁, hi₂⟩ := Finset.not_disjoint_iff.mp hdis
    have hz := hzero (σ i) ((hrow i).mp hi₁) i hi₂
    have horig : (∏ j : ι, M (σ j) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hz
    have hscaled : (∏ j : ι, (if σ j ∈ rows ∨ j ∈ cols then 1 else scale) * M (σ j) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz, mul_zero])
    simp only [Matrix.of_apply, horig, hscaled, mul_zero]

theorem det_scale_off_border {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K) (border : Finset ι) (scale : K)
    (hzero : ∀ i ∈ border, ∀ j ∈ border, M i j = 0) :
    (Matrix.of fun i j => (if i ∈ border ∨ j ∈ border then 1 else scale) * M i j).det =
      scale ^ (Fintype.card ι - 2 * border.card) * M.det := by
  simpa only [two_mul] using det_scale_off_borders M border border scale hzero

/-- Scaling precisely the nonnegative block contributes one factor per core
entry, with independent signed row and column labels. -/
theorem det_scaledCoreEntries {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rows cols : ι → ℤ) (p Y scale : K) :
    (Matrix.of fun i j => scaledCoreEntry p Y scale (rows i) (cols j)).det =
      scale ^ (Fintype.card ι -
        ((Finset.univ.filter (fun i => rows i < 0)).card +
          (Finset.univ.filter (fun j => cols j < 0)).card)) *
        (Matrix.of fun i j => borderedEntry p Y (rows i) (cols j)).det := by
  let R : Finset ι := Finset.univ.filter (fun i => rows i < 0)
  let C : Finset ι := Finset.univ.filter (fun j => cols j < 0)
  let M : Matrix ι ι K := Matrix.of fun i j => borderedEntry p Y (rows i) (cols j)
  have hR (i : ι) : i ∈ R ↔ rows i < 0 := by simp [R]
  have hC (j : ι) : j ∈ C ↔ cols j < 0 := by simp [C]
  have hzero (i) (hi : i ∈ R) (j) (hj : j ∈ C) : M i j = 0 := by
    simp [M, borderedEntry, (hR i).mp hi, (hC j).mp hj]
  change _ = scale ^ (Fintype.card ι - (R.card + C.card)) * M.det
  rw [← det_scale_off_borders M R C scale hzero]
  congr 1
  ext i j
  simp only [Matrix.of_apply, M, hR, hC, scaledCoreEntry]
  by_cases hi : rows i < 0 <;> by_cases hj : cols j < 0 <;>
    simp [hi, hj, le_of_not_gt, not_le_of_gt, borderedEntry]

/-- Scaling the core entries of the actual matrix multiplies its determinant
by `scale ^ height n`. -/
theorem det_scaledCoreMatrix (n : ℕ) (p Y scale : K) :
    (Matrix.of fun (i j : Fin (matrixSize n)) =>
      scaledCoreEntry p Y scale (selectedIndex n i) (selectedIndex n j)).det =
      scale ^ height n * gapDeterminant n p Y := by
  let border : Finset (Fin (matrixSize n)) := Finset.univ.filter (·.val < borderWidth n)
  have hborder (i : Fin (matrixSize n)) : i ∈ border ↔ selectedIndex n i < 0 := by
    simp [border, selectedIndex_neg_iff]
  have hcard : border.card = borderWidth n := by
    change (Finset.univ.filter (fun i : Fin (matrixSize n) => i.val < borderWidth n)).card = _
    rw [Fin.card_filter_val_lt, min_eq_right]
    unfold matrixSize
    omega
  have hzero : ∀ i ∈ border, ∀ j ∈ border, borderedMatrix n p Y i j = 0 := by
    intro i hi j hj
    simp [borderedMatrix, borderedEntry, (hborder i).mp hi, (hborder j).mp hj]
  have hscale := det_scale_off_border (borderedMatrix n p Y) border scale hzero
  have hsize : Fintype.card (Fin (matrixSize n)) - 2 * border.card = height n := by
    rw [Fintype.card_fin, hcard, matrixSize, Nat.add_sub_cancel]
  rw [hsize] at hscale
  rw [gapDeterminant, ← hscale]
  congr 1
  ext i j
  simp only [Matrix.of_apply, hborder, scaledCoreEntry, borderedMatrix]
  by_cases hi : selectedIndex n i < 0 <;> by_cases hj : selectedIndex n j < 0 <;>
    simp [hi, hj, le_of_not_gt, not_le_of_gt, borderedEntry]

end

end LambertGap
