module

public import IndexFrontTwoCount

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing
open scoped BigOperators
namespace FibFrame.Gates

def indexFrontGridSlots (lo hi : ℝ) (d : ℕ) : Finset ℤ :=
  Finset.Icc ⌈(lo-d-2)/4⌉ ⌊(hi-d-2)/4⌋

theorem mem_indexFrontGridSlots {lo hi : ℝ} {d : ℕ} {t : ℤ} :
    t ∈ indexFrontGridSlots lo hi d ↔ lo ≤ (indexFrontTwoLabel d t:ℝ) ∧
      (indexFrontTwoLabel d t:ℝ) ≤ hi := by
  unfold indexFrontGridSlots indexFrontTwoLabel
  rw [Finset.mem_Icc,Int.ceil_le,Int.le_floor]
  push_cast
  constructor
  · intro ⟨h₁,h₂⟩
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
  · intro ⟨h₁,h₂⟩
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩

def indexFrontGridAssignedPicks (lo hi : ℝ) (signs : Finset Bool) (d : ℕ) :
    Finset (Cell × IndexLabel) :=
  ((indexFrontGridSlots lo hi d).product signs).image (indexFrontTwoAssigned d)

def indexFrontGridLabels (lo hi : ℝ) (signs : Finset Bool) (n d : ℕ)
    (i : IndexCellNumber n) : Finset IndexLabel :=
  ((indexFrontGridAssignedPicks lo hi signs d).filter (fun a => a.1 = indexCells n i)).image Prod.snd

theorem mem_indexFrontGridLabels {lo hi : ℝ} {signs : Finset Bool}
    {n d : ℕ} {i : IndexCellNumber n} {a : IndexLabel} :
    a ∈ indexFrontGridLabels lo hi signs n d i ↔ ∃ t s,
      t ∈ indexFrontGridSlots lo hi d ∧ s ∈ signs ∧
      indexCells n i = indexFrontTwoCell d (indexFrontTwoLabel d t) ∧
      a = (indexFrontTwoLabel d t,s) := by
  unfold indexFrontGridLabels indexFrontGridAssignedPicks
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hy,hc⟩ := Finset.mem_filter.mp hy
    obtain ⟨⟨t,s⟩,ha,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨t,s,(Finset.mem_product.mp ha).1,(Finset.mem_product.mp ha).2,hc.symm,rfl⟩
  · rintro ⟨t,s,ht,hs,hi,rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨indexFrontTwoAssigned d (t,s),Finset.mem_filter.mpr ⟨?_,hi.symm⟩,rfl⟩
    exact Finset.mem_image.mpr ⟨(t,s),Finset.mem_product.mpr ⟨ht,hs⟩,rfl⟩

theorem indexFrontGrid_labels_mode {lo hi : ℝ} {signs : Finset Bool}
    {n d : ℕ} {i : IndexCellNumber n} {a : IndexLabel}
    (ha : a ∈ indexFrontGridLabels lo hi signs n d i) : (indexCells n i).1 = Mode.twoPos := by
  obtain ⟨t,s,ht,hs,hi,he⟩ := mem_indexFrontGridLabels.mp ha
  rw [hi]
  rfl

theorem indexFrontGrid_label_ext {n d : ℕ} {i : IndexCellNumber n} {w v : ℤ}
    (hw : (d:ℤ)<w) (hv : (d:ℤ)<v)
    (hI : indexCells n i = indexFrontTwoCell d w) (hJ : indexCells n i = indexFrontTwoCell d v) :
    w=v := by
  have hh := congrArg indexSpan (hI.symm.trans hJ)
  rw [indexFrontTwo_span d w hw,indexFrontTwo_span d v hv] at hh
  omega

theorem indexFrontGrid_label_gt {lo hi : ℝ} {d : ℕ} {t : ℤ} (hd : (d:ℝ)<lo)
    (ht : t ∈ indexFrontGridSlots lo hi d) : (d:ℤ) < indexFrontTwoLabel d t := by
  have hh := hd.trans_le (mem_indexFrontGridSlots.mp ht).1
  exact_mod_cast hh

theorem indexFrontGrid_mem_cell {lo : ℝ} (n d : ℕ) (t : ℤ) (hL : (d:ℝ)<lo)
    (hS : t ∈ indexFrontGridSlots lo (indexFrontTwoWindowHi n d) d) :
    indexFrontTwoCell d (indexFrontTwoLabel d t) ∈ cells n := by
  have hw := indexFrontGrid_label_gt hL hS
  have hR := Int.toNat_of_nonneg (indexFrontTwo_rem_pos d _ hw).le
  refine mem_cells_real.mpr ⟨indexFrontTwo_allowed d _ hw (indexFrontTwoLabel_phase d t),?_⟩
  have he : ((indexFrontTwoCell d (indexFrontTwoLabel d t)).2:ℝ) = (indexFrontTwoLabel d t:ℝ)-(d:ℝ) := by
    change (((indexFrontTwoRem d (indexFrontTwoLabel d t)).toNat:ℕ):ℝ) = _
    unfold indexFrontTwoRem at hR
    exact_mod_cast hR
  have hHi := (mem_indexFrontGridSlots.mp hS).2
  unfold indexFrontTwoWindowHi at hHi
  change ((indexFrontTwoCell d (indexFrontTwoLabel d t)).2:ℝ) ≤ 2*(Mode.twoPos.cutoff:ℝ)*n
  linarith only [he,hHi]

theorem indexFrontGridCount_eq (lo : ℝ) (signs : Finset Bool) (n d : ℕ) (hL : (d:ℝ)<lo) :
    (∑ i, (indexFrontGridLabels lo (indexFrontTwoWindowHi n d) signs n d i).card) =
      (indexFrontGridSlots lo (indexFrontTwoWindowHi n d) d).card * signs.card := by
  classical
  let S := indexFrontGridAssignedPicks lo (indexFrontTwoWindowHi n d) signs d
  have hs : (S : Set (Cell × IndexLabel)).MapsTo Prod.fst (cells n : Set Cell) := by
    intro a ha
    obtain ⟨⟨t,s⟩,ht,rfl⟩ := Finset.mem_image.mp ha
    exact indexFrontGrid_mem_cell n d t hL (Finset.mem_product.mp ht).1
  have hS := Finset.card_eq_sum_card_fiberwise (s:=S) (t:=cells n) hs
  rw [← Finset.sum_attach] at hS
  have hh (i : IndexCellNumber n) :
      (indexFrontGridLabels lo (indexFrontTwoWindowHi n d) signs n d i).card =
        (S.filter (fun x => x.1 = indexCells n i)).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy
  simp_rw [hh]
  have hIndex : (∑ i : IndexCellNumber n, (S.filter (fun x => x.1 = indexCells n i)).card) =
      ∑ b ∈ (cells n).attach, (S.filter (fun x => x.1 = b.val)).card :=
    Fintype.sum_equiv (indexOrder n) _ _ (fun _ => rfl)
  rw [hIndex,← hS]
  unfold S indexFrontGridAssignedPicks
  rw [Finset.card_image_of_injective _ (indexFrontTwoAssigned_inj d)]
  exact Finset.card_product _ _

theorem indexFrontGridSlots_lower (lo hi x : ℝ) (d : ℕ)
    (hW : hi-lo=2*x-2) :
    (1/2:ℝ)*max 0 x-2 ≤ (indexFrontGridSlots lo hi d).card := by
  let a := (lo-d-2)/4
  let b := (hi-d-2)/4
  have h₁ := Int.ceil_lt_add_one a
  have h₂ := Int.sub_one_lt_floor b
  have h₃ : (⌊b⌋+1-⌈a⌉:ℤ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℤ) := by omega
  have h₄ : (⌊b⌋:ℝ)+1-(⌈a⌉:ℝ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℝ) := by exact_mod_cast h₃
  have hh : b-a = (1/2:ℝ)*x-1/2 := by unfold a b; linarith only [hW]
  change _ ≤ ((Finset.Icc ⌈a⌉ ⌊b⌋).card:ℝ)
  rw [Int.card_Icc]
  rcases le_or_gt x 0 with h|h
  · rw [max_eq_left h]
    exact (by norm_num : (1/2:ℝ)*0-2 ≤ 0).trans (Nat.cast_nonneg _)
  · rw [max_eq_right h.le]
    linarith only [h₁,h₂,h₄,hh]

end FibFrame.Gates
