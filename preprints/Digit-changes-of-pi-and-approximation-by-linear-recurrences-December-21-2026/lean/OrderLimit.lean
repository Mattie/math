import SharpOrder
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# The minimum affine order of edited binary windows

Subtracting the first row from all other rows removes the constant term.
At d = floor(N/2), the d+1 centered columns belong to a vector space of
dimension N−d−1. The last nonzero coefficient of a dependence gives the
participating shift in the definition of Affine.
-/

namespace BinaryRank
open Filter Finset
open scoped Classical Topology

variable {N d : ℕ} {x : ℝ}

/-- Solve a finite relation for the last participating shift. -/
private theorem affine_of_relation (v : ℕ → Fin 2) (g : ℕ → ℝ) (z : ℝ)
    (nz : ∃ i ≤ d, g i ≠ 0)
    (rel : ∀ j, j+d < N → ∑ i ∈ range (d+1), g i * ((v (j+i)).val:ℝ) = z) :
    Affine v N d := by
  let D := (range (d+1)).filter fun i => g i ≠ 0
  have nonempty : D.Nonempty := by
    obtain ⟨i,hi,ne⟩ := nz
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),ne⟩⟩
  let m := D.max' nonempty
  obtain ⟨inside,ne⟩ := mem_filter.mp (show m ∈ D from max'_mem _ _)
  have hm : m ≤ d := by have := mem_range.mp inside; omega
  refine ⟨m,hm,z / g m,fun i => -g i.val / g m,?_⟩
  intro j hj
  have r : ∑ i ∈ range (m+1), g i * ((v (j+i)).val:ℝ) = z := by
    refine Eq.trans (sum_subset (range_mono (by omega : m+1 ≤ d+1)) ?_) (rel j hj)
    intro i hi out
    have off : g i = 0 := by
      by_contra bad
      have h : i ≤ m := le_max' D i (mem_filter.mpr ⟨hi,bad⟩)
      exact out (mem_range.mpr (by omega))
    rw [off,zero_mul]
  rw [sum_range_succ] at r
  apply mul_right_cancel₀ ne
  rw [add_mul,div_mul_cancel₀ _ ne,sum_mul]
  have aux : ∑ i : Fin m, -g i.val / g m * ((v (j+i.val)).val:ℝ) * g m =
      -(∑ i ∈ range m, g i * ((v (j+i)).val:ℝ)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => g i * ((v (j+i)).val:ℝ)),← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [mul_right_comm,div_mul_cancel₀ _ ne,neg_mul]
  rw [aux]
  linarith only [r]

/-- Every binary word has an affine recurrence of order at most floor(N/2),
including the empty word and the one-letter word. -/
theorem affine_half (v : ℕ → Fin 2) (N : ℕ) : Affine v N (N/2) := by
  let d := N/2
  let col (i : Fin (d+1)) (j : Fin (N-d-1)) :=
    ((v (j.val+1+i.val)).val:ℝ) - (v i.val).val
  have dep : ¬ LinearIndependent ℝ col := by
    intro independent
    have h := independent.fintype_card_le_finrank
    rw [Fintype.card_fin,Module.finrank_pi,Fintype.card_fin] at h
    unfold d at h
    omega
  obtain ⟨f,rel,i,hi⟩ := Fintype.not_linearIndependent_iff.mp dep
  let g (k : ℕ) := if hk : k < d+1 then f ⟨k,hk⟩ else 0
  have hg (k : Fin (d+1)) : g k.val = f k := by unfold g; rw [dite_eq_left k.isLt]
  apply affine_of_relation v g (∑ k ∈ range (d+1), g k * ((v k).val:ℝ))
  · exact ⟨i.val,Nat.le_of_lt_succ i.isLt,by rw [hg]; exact hi⟩
  intro j hj
  cases j with
  | zero => simp [d]
  | succ j =>
    let row : Fin (N-d-1) := ⟨j,by unfold d; omega⟩
    have e := congrFun rel row
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, col, row, mul_sub,
      sum_sub_distrib, sub_eq_zero] at e
    rw [← Fin.sum_univ_eq_sum_range (fun k => g k * ((v (j+1+k)).val:ℝ)) (d+1),
      ← Fin.sum_univ_eq_sum_range (fun k => g k * ((v k).val:ℝ)) (d+1)]
    simp only [hg]
    exact e

/-- Least nominal order, allowing a recurrence whose last nonzero shift is
smaller than that order. All windows are measured over ℝ. -/
noncomputable def affineOrder (v : ℕ → Fin 2) (N : ℕ) : ℕ :=
  Nat.find (show ∃ d, Affine v N d from ⟨N/2,affine_half v N⟩)

theorem affineOrder_spec (v : ℕ → Fin 2) (N : ℕ) : Affine v N (affineOrder v N) :=
  Nat.find_spec (show ∃ d, Affine v N d from ⟨N/2,affine_half v N⟩)

theorem affineOrder_min {v : ℕ → Fin 2} (h : Affine v N d) : affineOrder v N ≤ d :=
  Nat.find_min' (show ∃ d, Affine v N d from ⟨N/2,affine_half v N⟩) h

theorem affineOrder_le_half (v : ℕ → Fin 2) (N : ℕ) : affineOrder v N ≤ N/2 :=
  affineOrder_min (affine_half v N)

/-- The scale, offset, target digits and corrected positions may all vary.
The same constants C and E must work eventually. -/
theorem HalfOrder.tendsto_edited (h : HalfOrder x) (C E : ℕ)
    (n : ℕ → ℕ) (v : ℕ → ℕ → Fin 2)
    (valid : ∀ᶠ N : ℕ in atTop, n N ≤ C*N ∧
      ((range N).filter fun k => ⌊x * (2:ℝ)^(n N+k+1)⌋₊ % 2 ≠ (v N k).val).card ≤ E) :
    Tendsto (fun N => (affineOrder (v N) N:ℝ) / N) atTop (𝓝 (1/2:ℝ)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [eventually_gt_atTop (0:ℕ),valid,h C E (ε/2) (by positivity)] with N hp ok hN
  have pos : (0:ℝ) < N := by exact_mod_cast hp
  have low : 1/2-ε/2 ≤ (affineOrder (v N) N:ℝ) / N :=
    (le_div_iff₀ pos).mpr (hN _ _ ok.1 _ (affineOrder_spec _ _) ok.2)
  have high : (affineOrder (v N) N:ℝ) / N ≤ 1/2 := by
    apply (div_le_iff₀ pos).mpr
    have twice : 2*affineOrder (v N) N ≤ N := by have := affineOrder_le_half (v N) N; omega
    have twice' : 2*(affineOrder (v N) N:ℝ) ≤ N := by exact_mod_cast twice
    linarith only [twice']
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [low,high,hε]

/-- For nonnegative x, the fractional digits indexed from zero, using the
terminating expansion at dyadic rationals. -/
noncomputable def binaryDigit (x : ℝ) (k : ℕ) : Fin 2 :=
  ⟨⌊x * (2:ℝ)^(k+1)⌋₊ % 2,Nat.mod_lt _ (by decide)⟩

/-- Specialization to the unedited prefix. -/
theorem HalfOrder.tendsto_prefix (h : HalfOrder x) :
    Tendsto (fun N => (affineOrder (binaryDigit x) N:ℝ) / N) atTop (𝓝 (1/2:ℝ)) := by
  refine h.tendsto_edited 0 0 (fun _ => 0) (fun _ => binaryDigit x) ?_
  exact Eventually.of_forall fun N => by simp [binaryDigit]

theorem tendsto_prefix_of_sparseLower (hx : 0 ≤ x) (lower : SparseLower x) :
    Tendsto (fun N => (affineOrder (binaryDigit x) N:ℝ) / N) atTop (𝓝 (1/2:ℝ)) :=
  (halfOrder_of_sparseLower x hx lower).tendsto_prefix

end BinaryRank

#print axioms BinaryRank.affine_half
#print axioms BinaryRank.affineOrder_spec
#print axioms BinaryRank.affineOrder_min
#print axioms BinaryRank.affineOrder_le_half
#check BinaryRank.HalfOrder.tendsto_edited
#check BinaryRank.HalfOrder.tendsto_prefix
#print axioms BinaryRank.HalfOrder.tendsto_edited
#print axioms BinaryRank.HalfOrder.tendsto_prefix
#print axioms BinaryRank.tendsto_prefix_of_sparseLower
