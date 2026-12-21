module

public import IndexChargeGeometry

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass FibonacciSpacing
namespace FibFrame
namespace Gates

def indexSpan (b : Cell) : ℤ := ((24/b.1.slope:ℕ):ℤ)*b.2

theorem indexSpan_radius (b : Cell) : (indexSpan b : ℚ) = 48*indexRadius b := by
  rcases b with ⟨m,r⟩
  cases m <;> norm_num [indexSpan,indexRadius,Mode.slope] <;> ring

theorem indexSpan_height (b : Cell) :
    48*((height b.1 b.2:ℤ)-2) ≤ indexSpan b ∧
      indexSpan b < 48*((height b.1 b.2:ℤ)-1) := by
  rcases b with ⟨m,r⟩
  cases m <;> norm_num [indexSpan,height,Mode.slope] <;> omega

theorem indexSpan_posCell (f : IndexFamily) (d : ℕ) (w : ℤ) (h : f.left*d < 12*w) :
    indexSpan (f.posCell d w) = 12*w-f.left*d := by
  have hh := Int.toNat_of_nonneg (f.posRem_pos d w h).le
  cases f <;> norm_num [indexSpan,IndexFamily.posCell,IndexFamily.posMode,IndexFamily.posRem,
    IndexFamily.left,Mode.slope] at hh ⊢ <;> omega

theorem indexSpan_negCell (f : IndexFamily) (d : ℕ) (w : ℤ)
    (h : 12*w < f.right*d) (hw : f.parity w) :
    indexSpan (f.negCell d w) = f.right*d-12*w := by
  have hh := Int.toNat_of_nonneg (f.negRem_pos d w h hw).le
  cases f <;> norm_num [indexSpan,IndexFamily.negCell,IndexFamily.negMode,IndexFamily.negRem,
    IndexFamily.right,IndexFamily.parity,Mode.slope] at hh hw ⊢ <;> omega

theorem indexGateCenter_eq_span (b : Cell) (w : ℤ) :
    indexGateCenter b.1 b.2 w =
      if b.1.positive then 12*w - indexSpan b else 12*w + indexSpan b := rfl

theorem indexSpan_earlier (n : ℕ) {i j : Fin (Fintype.card (cells n : Type))}
    (h : j ∈ indexEarlier (indexCells n) i) :
    indexSpan (indexCells n j) ≤ indexSpan (indexCells n i) := by
  have hh := (Finset.mem_filter.mp h).2
  have hr := indexCells_radius n hh.1.le hh.2
  have hR : (indexSpan (indexCells n j):ℚ) ≤ indexSpan (indexCells n i) := by
    rw [indexSpan_radius,indexSpan_radius]
    exact mul_le_mul_of_nonneg_left hr (by decide)
  exact_mod_cast hR

def indexTrim (dist : ℤ) : ℕ := dist.toNat / 48 - 5

theorem indexTrim_bounds (L : ℤ) (h : 24 ≤ L) :
    (48*(indexTrim L:ℤ) ≤ L-24) ∧ L < 48*((indexTrim L:ℤ)+6) := by
  unfold indexTrim
  omega

theorem indexPos_short_tail {p e d : ℕ} (h : IndexRootParameters p e d)
    (hd : 200 ≤ d) (f : IndexFamily) (w : ℤ) (s : Bool) (hw : f.parity w)
    (hl : f.left*d < 12*w) (hr : f.right*d+24 ≤ 12*w) :
    let B := f.posCell d w
    let H := height B.1 B.2
    let k := indexTrim (12*w-f.right*d)
    k ≤ H ∧ (indexTail true k (H-k)).map (indexEval p e d (w,s)) = indexZeroBlock := by
  dsimp only
  let B := f.posCell d w
  let H := height B.1 B.2
  let k := indexTrim (12*w-f.right*d)
  have hS := indexSpan_height B
  rw [show B = f.posCell d w from rfl,indexSpan_posCell f d w hl] at hS
  change 48*((H:ℤ)-2) ≤ 12*w-f.left*d ∧ 12*w-f.left*d < 48*((H:ℤ)-1) at hS
  have hK := indexTrim_bounds (12*w-f.right*d) (by omega)
  change 48*(k:ℤ) ≤ _ ∧ _ < 48*((k:ℤ)+6) at hK
  have hLR : f.left*d < f.right*d := by cases f <;> simp [IndexFamily.left,IndexFamily.right] <;> omega
  have hKH : k ≤ H := by omega
  refine ⟨hKH,?_⟩
  let w₀ := w-4*(H:ℤ)
  have h₀ : 12*w₀+24 ≤ f.left*d := by dsimp [w₀]; omega
  have h₁ : f.right*d+24 ≤ 12*(w₀+4*((H-k:ℕ):ℤ)) := by dsimp [w₀]; omega
  obtain ⟨l,r,hle,hP⟩ := f.contains_pair d (H-k) w₀ hd h₀ h₁
    ((f.parity_shift w (-(H:ℤ))).mpr hw)
  apply indexTail_root_zero h (by omega) _ true k (H-k) l r hle
  change IndexPairWitness d (w-4*((k+(H-k):ℕ):ℤ)+4*(l:ℤ)) r
  rwa [Nat.add_sub_of_le hKH]

theorem indexNeg_short_tail {p e d : ℕ} (h : IndexRootParameters p e d)
    (hd : 200 ≤ d) (f : IndexFamily) (w : ℤ) (s : Bool) (hw : f.parity w)
    (hl : 12*w+24 ≤ f.left*d) (hr : 12*w < f.right*d) :
    let B := f.negCell d w
    let H := height B.1 B.2
    let k := indexTrim (f.left*d-12*w)
    k ≤ H ∧ (indexTail false k (H-k)).map (indexEval p e d (w,s)) = indexZeroBlock := by
  dsimp only
  let B := f.negCell d w
  let H := height B.1 B.2
  let k := indexTrim (f.left*d-12*w)
  have hS := indexSpan_height B
  rw [show B = f.negCell d w from rfl,indexSpan_negCell f d w hr hw] at hS
  change 48*((H:ℤ)-2) ≤ f.right*d-12*w ∧ f.right*d-12*w < 48*((H:ℤ)-1) at hS
  have hK := indexTrim_bounds (f.left*d-12*w) (by omega)
  change 48*(k:ℤ) ≤ _ ∧ _ < 48*((k:ℤ)+6) at hK
  have hLR : f.left*d < f.right*d := by cases f <;> simp [IndexFamily.left,IndexFamily.right] <;> omega
  have hKH : k ≤ H := by omega
  refine ⟨hKH,?_⟩
  let w₀ := w+4*(k:ℤ)
  have h₀ : 12*w₀+24 ≤ f.left*d := by dsimp [w₀]; omega
  have h₁ : f.right*d+24 ≤ 12*(w₀+4*((H-k:ℕ):ℤ)) := by dsimp [w₀]; omega
  obtain ⟨l,r,hle,hP⟩ := f.contains_pair d (H-k) w₀ hd h₀ h₁
    ((f.parity_shift w (k:ℤ)).mpr hw)
  exact indexTail_root_zero h (by omega) _ false k (H-k) l r hle hP

end Gates
end FibFrame
