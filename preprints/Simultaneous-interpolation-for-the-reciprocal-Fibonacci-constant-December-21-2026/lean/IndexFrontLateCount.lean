module

public import IndexFrontEvenCount
public import IndexFrontLateCharge

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing
open FibonacciMassCross (rankRamp)
open scoped BigOperators
namespace FibFrame.Gates

def indexFrontLateFalseLabels (n d : ℕ) (i : IndexCellNumber n) : Finset IndexLabel :=
  indexFrontGridLabels (indexFrontEvenWindowLo n d) (indexFrontTwoWindowHi n d) {false} n d i

def indexFrontLateTrueLabels (n d : ℕ) (i : IndexCellNumber n) : Finset IndexLabel :=
  indexFrontGridLabels (indexFrontLateWindowLo n d) (indexFrontTwoWindowHi n d) {true} n d i

def indexFrontLateLabels (n d : ℕ) (i : IndexCellNumber n) : Finset IndexLabel :=
  if d%4=2 then indexFrontLateFalseLabels n d i ∪ indexFrontLateTrueLabels n d i
  else indexFrontEvenLabels n d i

theorem indexFrontLateSigns_disjoint (n d : ℕ) (i : IndexCellNumber n) :
    Disjoint (indexFrontLateFalseLabels n d i) (indexFrontLateTrueLabels n d i) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨t,s,ht,hs,hi,h₁⟩ := mem_indexFrontGridLabels.mp hx
  obtain ⟨u,v,hu,hv,hj,h₂⟩ := mem_indexFrontGridLabels.mp hy
  have hh : s=v := congrArg Prod.snd (h₁.symm.trans h₂)
  change s ∈ ({false} : Finset Bool) at hs
  change v ∈ ({true} : Finset Bool) at hv
  simp only [Finset.mem_singleton] at hs hv
  rw [hs,hv] at hh
  contradiction

theorem indexFrontLateLabels_contains_even (n d : ℕ) (i : IndexCellNumber n) :
    indexFrontEvenLabels n d i ⊆ indexFrontLateLabels n d i := by
  intro a ha
  unfold indexFrontLateLabels
  by_cases h : d%4=2
  · rw [ite_eq_left h]
    have he : d%2=0 := by omega
    unfold indexFrontEvenLabels at ha
    rw [ite_eq_left he] at ha
    obtain ⟨t,s,ht,hs,hi,rfl⟩ := mem_indexFrontGridLabels.mp ha
    apply Finset.mem_union.mpr
    cases s
    · exact Or.inl (mem_indexFrontGridLabels.mpr ⟨t,false,ht,by simp,hi,rfl⟩)
    · right
      obtain ⟨h₁,h₂⟩ := mem_indexFrontGridSlots.mp ht
      exact mem_indexFrontGridLabels.mpr ⟨t,true,
        mem_indexFrontGridSlots.mpr ⟨(indexFrontLateLo_le n d).trans h₁,h₂⟩,by simp,hi,rfl⟩
  · simpa [h] using ha

theorem indexFrontLateLabels_contains_first (n d : ℕ) (i : IndexCellNumber n) :
    indexFrontTwoLabels n d i ⊆ indexFrontLateLabels n d i :=
  (indexFrontEvenLabels_contains_first n d i).trans (indexFrontLateLabels_contains_even n d i)

theorem indexFrontLateLabels_mode {n d : ℕ} {i : IndexCellNumber n} {a : IndexLabel}
    (ha : a ∈ indexFrontLateLabels n d i) : (indexCells n i).1 = Mode.twoPos := by
  unfold indexFrontLateLabels at ha
  split at ha
  · rcases Finset.mem_union.mp ha with ha|ha
    · exact indexFrontGrid_labels_mode ha
    · exact indexFrontGrid_labels_mode ha
  · exact indexFrontEvenLabels_mode ha

theorem indexFrontLateLabels_charged {p e d n : ℕ} (h : IndexRootParameters p e d) (hd : 400 < d)
    (i : IndexCellNumber n) (a : IndexLabel) (ha : a ∈ indexFrontLateLabels n d i) :
    IndexCharged (indexCells n) i p e d a := by
  unfold indexFrontLateLabels at ha
  split at ha
  · rename_i h4
    rcases Finset.mem_union.mp ha with ha|ha
    · obtain ⟨t,s,ht,hs,hi,rfl⟩ := mem_indexFrontGridLabels.mp ha
      exact indexFront_two_even_charge h hd _ s (by omega) (indexFrontTwoLabel_phase d t)
        (mem_indexFrontGridSlots.mp ht).1 i hi
    · obtain ⟨t,s,ht,hs,hi,rfl⟩ := mem_indexFrontGridLabels.mp ha
      change s ∈ ({true} : Finset Bool) at hs
      obtain rfl := Finset.mem_singleton.mp hs
      exact indexFront_two_late_charge h hd _ h4 (indexFrontTwoLabel_phase d t)
        (mem_indexFrontGridSlots.mp ht).1 i hi
  · exact indexFrontEvenLabels_charged h hd i a ha

theorem indexFrontLateLabels_coordinates {n d : ℕ} {i : IndexCellNumber n} {w : ℤ} {s : Bool}
    (ha : (w,s) ∈ indexFrontLateLabels n d i) :
    (d:ℤ)<w ∧ indexCells n i = indexFrontTwoCell d w := by
  unfold indexFrontLateLabels at ha
  split at ha
  · rcases Finset.mem_union.mp ha with ha|ha
    · obtain ⟨t,v,ht,hs,hi,he⟩ := mem_indexFrontGridLabels.mp ha
      cases he
      exact ⟨indexFrontGrid_label_gt (indexFrontEvenLo_gt n d) ht,hi⟩
    · obtain ⟨t,v,ht,hs,hi,he⟩ := mem_indexFrontGridLabels.mp ha
      cases he
      exact ⟨indexFrontGrid_label_gt (indexFrontLateLo_gt n d) ht,hi⟩
  · exact indexFrontEvenLabels_coordinates ha

theorem indexFrontLateLabels_separated {d n : ℕ} (i : IndexCellNumber n) (a b : IndexLabel)
    (ha : a ∈ indexFrontLateLabels n d i) (hb : b ∈ indexFrontLateLabels n d i) (hne : a ≠ b) :
    indexLabelSeparated d a b := by
  rcases a with ⟨w,s⟩
  rcases b with ⟨v,t⟩
  obtain ⟨hw,hi⟩ := indexFrontLateLabels_coordinates ha
  obtain ⟨hv,hj⟩ := indexFrontLateLabels_coordinates hb
  have he := indexFrontGrid_label_ext hw hv hi hj
  exact Or.inr ⟨he,fun hs => hne (Prod.ext he hs)⟩

theorem indexFrontLate_slots_lower (n d : ℕ) :
    (1/2:ℝ)*rankRamp ((Numeric.z-Numeric.a:ℚ):ℝ) 8 n d-2 ≤
      (indexFrontGridSlots (indexFrontLateWindowLo n d) (indexFrontTwoWindowHi n d) d).card := by
  apply indexFrontGridSlots_lower
  unfold indexFrontLateWindowLo indexFrontTwoWindowHi Mode.cutoff
  push_cast
  ring

def indexFrontLateCount (n d : ℕ) : ℕ := ∑ j, (indexFrontLateLabels n d j).card

theorem indexFrontLateCount_lower (n d : ℕ) :
    rankRamp ((Numeric.z-Numeric.b:ℚ):ℝ) 6 n d+
      (if d%2=0 then rankRamp ((Numeric.z-Numeric.i:ℚ):ℝ) 6 n d-
        rankRamp ((Numeric.z-Numeric.b:ℚ):ℝ) 6 n d else 0)+
      (if d%4=2 then (1/2:ℝ)*(rankRamp ((Numeric.z-Numeric.a:ℚ):ℝ) 8 n d-
        rankRamp ((Numeric.z-Numeric.i:ℚ):ℝ) 6 n d) else 0)-4 ≤ (indexFrontLateCount n d:ℝ) := by
  by_cases h : d%4=2
  · have he : d%2=0 := by omega
    have hCard (i : IndexCellNumber n) :
        (indexFrontLateFalseLabels n d i ∪ indexFrontLateTrueLabels n d i).card =
          (indexFrontLateFalseLabels n d i).card + (indexFrontLateTrueLabels n d i).card :=
      Finset.card_union_of_disjoint (indexFrontLateSigns_disjoint n d i)
    simp only [h,he,ite_true,indexFrontLateCount,indexFrontLateLabels,hCard,Finset.sum_add_distrib]
    unfold indexFrontLateFalseLabels indexFrontLateTrueLabels
    rw [indexFrontGridCount_eq _ _ _ _ (indexFrontEvenLo_gt n d),
      indexFrontGridCount_eq _ _ _ _ (indexFrontLateLo_gt n d)]
    simp only [Finset.card_singleton,mul_one,Nat.cast_add]
    linarith only [indexFrontEven_slots_lower n d,indexFrontLate_slots_lower n d]
  · simpa [indexFrontLateCount,indexFrontEvenCount,indexFrontLateLabels,h] using indexFrontEvenCount_lower n d

end FibFrame.Gates
