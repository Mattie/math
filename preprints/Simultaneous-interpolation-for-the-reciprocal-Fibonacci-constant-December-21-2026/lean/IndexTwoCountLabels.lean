module

public import IndexPlusMiddleCredit

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing
open scoped BigOperators
namespace FibFrame.Gates

def indexTwoConditions (n d : ℕ) (i : IndexCellNumber n) (w : ℤ) : Prop :=
  indexCells n i = IndexFamily.firstEven.negCell d w ∧ w%2=0 ∧ 2 ≤ |w| ∧
    12*w+24 ≤ 3*(d:ℤ) ∧ (w:ℝ) ≤ 2*(Mode.onePos.cutoff:ℝ)*n

def indexTwoLabels (n d : ℕ) (i : IndexCellNumber n) : Finset IndexLabel := by
  classical
  exact (indexMiddleLabels n d i).filter (fun a => indexTwoConditions n d i a.1)

theorem indexTwoLabels_subset (n d : ℕ) (i : IndexCellNumber n) :
    indexTwoLabels n d i ⊆ indexMiddleLabels n d i := by
  classical
  exact Finset.filter_subset _ _

theorem indexTwoLabels_conditions {n d : ℕ} {i : IndexCellNumber n} {w : ℤ} {s : Bool}
    (h : (w,s) ∈ indexTwoLabels n d i) :
    indexCells n i = IndexFamily.firstEven.negCell d w ∧ w%2=0 ∧ 2 ≤ |w| ∧
      12*w+24 ≤ 3*(d:ℤ) ∧ (w:ℝ) ≤ 2*(Mode.onePos.cutoff:ℝ)*n := by
  classical
  exact (Finset.mem_filter.mp h).2

def indexTwoWindowLo (n d : ℕ) : ℝ := (d:ℝ)/2 - 2*(Mode.eightNeg.cutoff:ℝ)*n + 2
def indexTwoWindowHi (n d : ℕ) : ℝ := min ((d:ℝ)/4) (2*(Mode.onePos.cutoff:ℝ)*n) - 2

def indexTwoRawSlots (n d : ℕ) : Finset ℤ :=
  Finset.Icc ⌈indexTwoWindowLo n d/2⌉ ⌊indexTwoWindowHi n d/2⌋

def indexTwoSlots (n d : ℕ) : Finset ℤ := (indexTwoRawSlots n d).erase 0

theorem indexTwo_slot_bounds {n d : ℕ} {t : ℤ} (ht : t ∈ indexTwoSlots n d) :
    t ≠ 0 ∧ indexTwoWindowLo n d ≤ 2*(t:ℝ) ∧ 2*(t:ℝ) ≤ indexTwoWindowHi n d := by
  obtain ⟨hne,hs⟩ := Finset.mem_erase.mp ht
  rw [indexTwoRawSlots,Finset.mem_Icc,Int.ceil_le,Int.le_floor] at hs
  exact ⟨hne,by linarith only [hs.1],by linarith only [hs.2]⟩

private theorem indexTwo_label (t : ℤ) : IndexFamily.firstEven.label t = 2*t := by
  simp [IndexFamily.label,IndexFamily.period,IndexFamily.phase]

theorem indexTwo_slot_geometry {n d : ℕ} (hd : 400 < d) {t : ℤ}
    (ht : t ∈ indexTwoSlots n d) :
    t ∈ IndexFamily.firstEven.slots n d ∧ 12*(2*t)+24 ≤ 3*(d:ℤ) := by
  obtain ⟨_,hl,hh⟩ := indexTwo_slot_bounds ht
  have hcap := (le_min_iff.mp (show 2*(t:ℝ)+2 ≤
      min ((d:ℝ)/4) (2*(Mode.onePos.cutoff:ℝ)*n) by
    unfold indexTwoWindowHi at hh
    linarith only [hh])).1
  have hguard : 12*(2*t)+24 ≤ 3*(d:ℤ) := by
    exact_mod_cast (show 12*(2*(t:ℝ))+24 ≤ 3*(d:ℝ) by linarith only [hcap])
  refine ⟨IndexFamily.mem_slots.mpr ?_,hguard⟩
  rw [indexTwo_label]
  push_cast
  have hd' : (0:ℤ) < d := by omega
  change (d:ℝ)/2-2*(Numeric.c:ℝ)*n+2 ≤ 2*(t:ℝ) at hl
  refine ⟨?_,?_,?_⟩
  · simp only [IndexFamily.windowLo,IndexFamily.right,IndexFamily.negMode,Mode.cutoff,Int.cast_ofNat]
    linarith only [hl]
  · simp only [IndexFamily.windowHi,IndexFamily.left,IndexFamily.posMode,Mode.cutoff,Int.cast_ofNat]
    have hb : 0 ≤ (Numeric.b:ℝ) := by norm_num [Numeric.b]
    have hbd : 0 ≤ (2:ℝ)*(Numeric.b:ℝ)*n := mul_nonneg (mul_nonneg (by norm_num) hb) (by positivity)
    linarith only [hcap,hbd,Nat.cast_nonneg (α:=ℝ) d]
  · unfold IndexFamily.guard
    simp only [IndexFamily.left,IndexFamily.right]
    exact ⟨Or.inl (by omega),Or.inl (by omega)⟩

theorem indexTwo_slot_cell {n d : ℕ} (hd : 400 < d) {t : ℤ} (ht : t ∈ indexTwoSlots n d) :
    IndexFamily.firstEven.negCell d (2*t) ∈ cells n := by
  obtain ⟨hs,hroom⟩ := indexTwo_slot_geometry hd ht
  have hc := indexChargeCell_mem IndexFamily.firstEven (show 0<d by omega) hs
  rw [indexTwo_label,IndexFamily.chargeCell,ite_eq_left] at hc
  · exact hc
  · simp only [IndexFamily.right]
    omega

theorem indexTwo_slot_in_labels {n d : ℕ} (hd : 400 < d) {t : ℤ} (ht : t ∈ indexTwoSlots n d)
    (s : Bool) (i : IndexCellNumber n) (hi : indexCells n i = IndexFamily.firstEven.negCell d (2*t)) :
    (2*t,s) ∈ indexTwoLabels n d i := by
  classical
  obtain ⟨hs,hroom⟩ := indexTwo_slot_geometry hd ht
  obtain ⟨hne,_,hhi⟩ := indexTwo_slot_bounds ht
  have habs : 2 ≤ |2*t| := by
    rcases lt_or_gt_of_ne hne with h|h
    · rw [abs_of_neg (by omega)]
      omega
    · rw [abs_of_pos (by omega)]
      omega
  apply Finset.mem_filter.mpr
  refine ⟨?_,hi,by omega,habs,hroom,?_⟩
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (mem_indexLabels.mpr
      ⟨.firstEven,t,s,hs,by simp [IndexFamily.signs],by
        rw [hi,indexTwo_label,IndexFamily.chargeCell,ite_eq_left]
        simp only [IndexFamily.right]
        omega,by rw [indexTwo_label]⟩))))
  · have h := (le_min_iff.mp (show 2*(t:ℝ)+2 ≤
        min ((d:ℝ)/4) (2*(Mode.onePos.cutoff:ℝ)*n) by
      unfold indexTwoWindowHi at hhi
      linarith only [hhi])).2
    push_cast
    linarith only [h]

def indexTwoAssign (d : ℕ) (a : ℤ × Bool) : Cell × IndexLabel :=
  (IndexFamily.firstEven.negCell d (2*a.1),(2*a.1,a.2))

theorem indexTwo_labelCount_ge (n d : ℕ) (hd : 400 < d) :
    2*(indexTwoSlots n d).card ≤ ∑ i, (indexTwoLabels n d i).card := by
  classical
  let S := ((indexTwoSlots n d).product (Finset.univ : Finset Bool)).image (indexTwoAssign d)
  have hS : (S : Set (Cell × IndexLabel)).MapsTo Prod.fst (cells n : Set Cell) := by
    intro a ha
    obtain ⟨⟨t,s⟩,hs,rfl⟩ := Finset.mem_image.mp ha
    exact indexTwo_slot_cell hd (Finset.mem_product.mp hs).1
  have hinj : Function.Injective (indexTwoAssign d) := by
    rintro ⟨t,s⟩ ⟨u,v⟩ he
    have h₁ := congrArg (fun z : Cell × IndexLabel => z.2.1) he
    have h₂ := congrArg (fun z : Cell × IndexLabel => z.2.2) he
    change 2*t=2*u at h₁
    change s=v at h₂
    exact Prod.ext (by omega) h₂
  have hcard : S.card = 2*(indexTwoSlots n d).card := by
    rw [show S = _ from rfl,Finset.card_image_of_injective _ hinj]
    calc
      _ = (indexTwoSlots n d).card * (Finset.univ : Finset Bool).card := Finset.card_product _ _
      _ = _ := by simp [Nat.mul_comm]
  have hfib := Finset.card_eq_sum_card_fiberwise (s:=S) (t:=cells n) hS
  rw [← Finset.sum_attach] at hfib
  have hIndex : (∑ i : IndexCellNumber n, (S.filter (fun x => x.1 = indexCells n i)).card) =
      ∑ b ∈ (cells n).attach, (S.filter (fun x => x.1 = b.val)).card :=
    Fintype.sum_equiv (indexOrder n) _ _ (fun _ => rfl)
  rw [← hcard,hfib,← hIndex]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.card_le_card_of_injOn Prod.snd _
  · intro a ha b hb h
    exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) h
  · intro a ha
    obtain ⟨ha,hCell⟩ := Finset.mem_filter.mp ha
    obtain ⟨⟨t,s⟩,ht,rfl⟩ := Finset.mem_image.mp ha
    exact indexTwo_slot_in_labels hd (Finset.mem_product.mp ht).1 s i hCell.symm

end FibFrame.Gates
