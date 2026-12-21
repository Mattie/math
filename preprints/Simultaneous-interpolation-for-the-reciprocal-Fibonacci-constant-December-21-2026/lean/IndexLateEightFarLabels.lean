module

public import IndexLateEightFarCharge
public import IndexLateEightFarCount

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing
open FibonacciMassCross (rankRamp)
open scoped BigOperators
namespace FibFrame.Gates

def indexLateEightFarOtherSigns (d : ℕ) (odd : Bool) : Finset Bool :=
  Finset.univ \ indexTailEightSigns d odd

def indexLateEightFarCleanLabels (n d : ℕ) (i : IndexCellNumber n) :=
  indexLateEightFarLabels (indexTailEightSigns d) n d i

def indexLateEightFarOtherLabels (n d : ℕ) (i : IndexCellNumber n) :=
  indexLateEightFarLabels (indexLateEightFarOtherSigns d) n d i

theorem indexLateEightFarLabels_double {p e d n : ℕ} (h : IndexRootParameters p e d)
    (he : e=(Nat.fib d).factorization p) (P : IndexPivotData) (hp : ¬p ∣ P.c.natAbs)
    (hd : 400 < d) (S : Bool → Finset Bool) (i : IndexCellNumber n) (a : IndexLabel)
    (ha : a∈indexLateEightFarLabels S n d i) : IndexEndDoubleCharged (indexCells n) i p e d a := by
  obtain ⟨odd,t,s,ht,hs,hi,rfl⟩ := mem_indexLateEightFarLabels.mp ha
  obtain ⟨hw,hLo,hHi,hCap⟩ := indexLateEightFar_record ht
  exact indexLateEight_far_double h he P hp hd _ s hw hLo hHi hCap hi

theorem indexLateEightFarCleanLabels_triple {p e d n : ℕ} (h : IndexRootParameters p e d)
    (he : e=(Nat.fib d).factorization p) (P : IndexPivotData) (hp : ¬p ∣ P.c.natAbs)
    (hd : 400 < d) (i : IndexCellNumber n) (a : IndexLabel)
    (ha : a∈indexLateEightFarCleanLabels n d i) : IndexTripleCharged (indexCells n) i p e d a := by
  obtain ⟨odd,t,s,ht,hs,hi,rfl⟩ := mem_indexLateEightFarLabels.mp ha
  obtain ⟨_,hLo,hHi,hCap⟩ := indexLateEightFar_record ht
  exact indexLateEight_far_triple h he P hp hd _ s (indexTailEight_count_phase odd t hs) hLo hHi hCap hi

theorem indexLateEightFarCleanLabels_tail (n d : ℕ) (i : IndexCellNumber n) :
    indexLateEightFarCleanLabels n d i ⊆ indexTailEightLabels n d i := by
  intro a ha
  obtain ⟨odd,t,s,ht,hs,hi,rfl⟩ := mem_indexLateEightFarLabels.mp ha
  exact mem_indexTailEightLabels.mpr ⟨odd,t,s,indexLateEightFar_subset_slots odd n d ht,hs,hi,rfl⟩

theorem indexLateEightFarOtherLabels_not_tail (n d : ℕ) (i : IndexCellNumber n) :
    Disjoint (indexLateEightFarOtherLabels n d i) (indexTailEightLabels n d i) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  obtain ⟨odd,t,s,ht,hs,hi,rfl⟩ := mem_indexLateEightFarLabels.mp ha
  obtain ⟨oth,u,v,hu,hv,hj,he⟩ := mem_indexTailEightLabels.mp hb
  have hodd := indexPlusNegLabel_congr (congrArg Prod.fst he)
  have hsv : s=v := congrArg Prod.snd he
  subst oth
  subst v
  exact (Finset.mem_sdiff.mp hs).2 hv

theorem indexLateEightFarLabels_mode {n d : ℕ} {i : IndexCellNumber n} {S : Bool→Finset Bool}
    {a : IndexLabel} (ha : a∈indexLateEightFarLabels S n d i) : (indexCells n i).1=.eightNeg := by
  obtain ⟨odd,t,s,ht,hs,hi,rfl⟩ := mem_indexLateEightFarLabels.mp ha
  rw [hi]
  rfl

theorem indexLateEightFarLabels_separated {n d : ℕ} {S T : Bool→Finset Bool} (i : IndexCellNumber n)
    (a b : IndexLabel) (ha : a∈indexLateEightFarLabels S n d i)
    (hb : b∈indexLateEightFarLabels T n d i) (hne : a≠b) : indexLabelSeparated d a b := by
  obtain ⟨odd,t,s,ht,hs,hi,rfl⟩ := mem_indexLateEightFarLabels.mp ha
  obtain ⟨oth,u,v,hu,hv,hj,rfl⟩ := mem_indexLateEightFarLabels.mp hb
  have h₀ := (indexLateEightFar_record ht).2.2.1
  have h₁ := (indexLateEightFar_record hu).2.2.1
  have he := indexPlusNegCell_label_inj (by omega) (by omega) (hi.symm.trans hj)
  exact Or.inr ⟨he,fun hh => hne (Prod.ext he hh)⟩

theorem indexLateEightFarClean_count_lower (n d : ℕ) (hd : 0<d) :
    rankRamp Numeric.c (8/5) n d-6≤
      ((∑ i, (indexLateEightFarCleanLabels n d i).card : ℕ):ℝ) := by
  have h := indexLateEightFar_count_lower (indexTailEightSigns d) n d hd
  have hs : (∑ odd : Bool,(indexTailEightSigns d odd).card)=2 := by
    rw [Fintype.sum_bool]
    by_cases hp : d%2=0 <;> simp [indexTailEightSigns,hp]
  rw [hs] at h
  unfold indexLateEightFarCleanLabels
  convert h using 1
  push_cast
  ring

theorem indexLateEightFarOther_count_lower (n d : ℕ) (hd : 0<d) :
    rankRamp Numeric.c (8/5) n d-6≤
      ((∑ i, (indexLateEightFarOtherLabels n d i).card : ℕ):ℝ) := by
  have h := indexLateEightFar_count_lower (indexLateEightFarOtherSigns d) n d hd
  have hs : (∑ odd : Bool,(indexLateEightFarOtherSigns d odd).card)=2 := by
    rw [Fintype.sum_bool]
    by_cases hp : d%2=0
    · simp only [indexLateEightFarOtherSigns,indexTailEightSigns,hp,ite_true]
      decide
    · simp only [indexLateEightFarOtherSigns,indexTailEightSigns,hp,ite_false]
      decide
  rw [hs] at h
  unfold indexLateEightFarOtherLabels
  convert h using 1
  push_cast
  ring

end FibFrame.Gates
