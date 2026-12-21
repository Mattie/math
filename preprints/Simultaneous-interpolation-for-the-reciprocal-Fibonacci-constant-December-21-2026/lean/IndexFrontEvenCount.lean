module

public import IndexFrontGridCount
public import IndexFrontEvenCharge

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing
open FibonacciMassCross (rankRamp)
open scoped BigOperators
namespace FibFrame.Gates

theorem indexFrontEvenLo_gt (n d : ℕ) : (d:ℝ) < indexFrontEvenWindowLo n d := by
  have hI : 0 ≤ (Mode.sixOther.cutoff:ℝ)*n :=
    mul_nonneg (cutoff_range _).1.le (Nat.cast_nonneg n)
  unfold indexFrontEvenWindowLo
  linarith only [hI,Nat.cast_nonneg (α:=ℝ) d]

theorem indexFrontEvenLo_le (n d : ℕ) :
    indexFrontEvenWindowLo n d ≤ indexFrontTwoWindowLo n d := by
  have hh : (Mode.sixOther.cutoff:ℝ) ≤ (Mode.sixPos.cutoff:ℝ) := by
    norm_num [Mode.cutoff,Numeric.i,Numeric.b]
  have hN := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) n)
  unfold indexFrontEvenWindowLo indexFrontTwoWindowLo
  linarith only [hN]

def indexFrontEvenWideLabels (n d : ℕ) (i : IndexCellNumber n) : Finset IndexLabel :=
  indexFrontGridLabels (indexFrontEvenWindowLo n d) (indexFrontTwoWindowHi n d)
    Finset.univ n d i

def indexFrontEvenLabels (n d : ℕ) (i : IndexCellNumber n) : Finset IndexLabel :=
  if d%2=0 then indexFrontEvenWideLabels n d i else indexFrontTwoLabels n d i

theorem indexFrontEvenLabels_contains_first (n d : ℕ) (i : IndexCellNumber n) :
    indexFrontTwoLabels n d i ⊆ indexFrontEvenLabels n d i := by
  intro a ha
  unfold indexFrontEvenLabels
  by_cases h : d%2=0
  · rw [ite_eq_left h]
    obtain ⟨t,s,ht,hi,rfl⟩ := mem_indexFrontTwoLabels.mp ha
    obtain ⟨h₁,h₂⟩ := mem_indexFrontTwoSlots.mp ht
    exact mem_indexFrontGridLabels.mpr ⟨t,s,
      mem_indexFrontGridSlots.mpr ⟨(indexFrontEvenLo_le n d).trans h₁,h₂⟩,
      Finset.mem_univ _,hi,rfl⟩
  · simpa [h] using ha

theorem indexFrontEvenLabels_mode {n d : ℕ} {i : IndexCellNumber n} {a : IndexLabel}
    (ha : a ∈ indexFrontEvenLabels n d i) : (indexCells n i).1 = Mode.twoPos := by
  unfold indexFrontEvenLabels at ha
  split at ha
  · exact indexFrontGrid_labels_mode ha
  · exact indexFrontTwoLabels_mode ha

theorem indexFrontEvenLabels_charged {p e d n : ℕ} (h : IndexRootParameters p e d) (hd : 400 < d)
    (i : IndexCellNumber n) (a : IndexLabel) (ha : a ∈ indexFrontEvenLabels n d i) :
    IndexCharged (indexCells n) i p e d a := by
  unfold indexFrontEvenLabels at ha
  split at ha
  · rename_i he
    obtain ⟨t,s,ht,hs,hi,rfl⟩ := mem_indexFrontGridLabels.mp ha
    exact indexFront_two_even_charge h hd _ s he (indexFrontTwoLabel_phase d t)
      (mem_indexFrontGridSlots.mp ht).1 i hi
  · exact indexFrontTwoLabels_charged h hd i a ha

theorem indexFrontEvenLabels_coordinates {n d : ℕ} {i : IndexCellNumber n} {w : ℤ} {s : Bool}
    (ha : (w,s) ∈ indexFrontEvenLabels n d i) :
    (d:ℤ)<w ∧ indexCells n i = indexFrontTwoCell d w := by
  unfold indexFrontEvenLabels at ha
  split at ha
  · obtain ⟨t,v,ht,hs,hi,he⟩ := mem_indexFrontGridLabels.mp ha
    cases he
    exact ⟨indexFrontGrid_label_gt (indexFrontEvenLo_gt n d) ht,hi⟩
  · obtain ⟨t,v,ht,hi,he⟩ := mem_indexFrontTwoLabels.mp ha
    cases he
    have hh := indexFrontTwo_room n d _ (mem_indexFrontTwoSlots.mp ht).1
    exact ⟨by omega,hi⟩

theorem indexFrontEvenLabels_separated {d n : ℕ} (i : IndexCellNumber n) (a b : IndexLabel)
    (ha : a ∈ indexFrontEvenLabels n d i) (hb : b ∈ indexFrontEvenLabels n d i) (hne : a ≠ b) :
    indexLabelSeparated d a b := by
  rcases a with ⟨w,s⟩
  rcases b with ⟨v,t⟩
  obtain ⟨hw,hi⟩ := indexFrontEvenLabels_coordinates ha
  obtain ⟨hv,hj⟩ := indexFrontEvenLabels_coordinates hb
  exact Or.inr ⟨indexFrontGrid_label_ext hw hv hi hj,
    fun hs => hne (Prod.ext (indexFrontGrid_label_ext hw hv hi hj) hs)⟩

theorem indexFrontEven_slots_lower (n d : ℕ) :
    (1/2:ℝ)*rankRamp ((Numeric.z-Numeric.i:ℚ):ℝ) 6 n d-2 ≤
      (indexFrontGridSlots (indexFrontEvenWindowLo n d) (indexFrontTwoWindowHi n d) d).card := by
  apply indexFrontGridSlots_lower
  unfold indexFrontEvenWindowLo indexFrontTwoWindowHi Mode.cutoff
  push_cast
  ring

def indexFrontEvenCount (n d : ℕ) : ℕ := ∑ j, (indexFrontEvenLabels n d j).card

theorem indexFrontEvenCount_lower (n d : ℕ) :
    rankRamp ((Numeric.z-Numeric.b:ℚ):ℝ) 6 n d+
      (if d%2=0 then rankRamp ((Numeric.z-Numeric.i:ℚ):ℝ) 6 n d-
        rankRamp ((Numeric.z-Numeric.b:ℚ):ℝ) 6 n d else 0)-4 ≤ (indexFrontEvenCount n d:ℝ) := by
  by_cases h : d%2=0
  · simp only [h,ite_true,indexFrontEvenCount,indexFrontEvenLabels,indexFrontEvenWideLabels]
    rw [indexFrontGridCount_eq _ _ _ _ (indexFrontEvenLo_gt n d)]
    simp only [Nat.cast_mul,Finset.card_univ,Fintype.card_bool,Nat.cast_ofNat]
    linarith only [indexFrontEven_slots_lower n d]
  · simpa [indexFrontEvenCount,indexFrontTwoCount,indexFrontEvenLabels,h] using indexFrontTwoCount_lower n d

end FibFrame.Gates
