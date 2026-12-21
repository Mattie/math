module

public import IndexSharedPeriodLabels
public import IndexSharedPeriodNegative
public import IndexSharedPeriodNegativeCount

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing FibonacciMassCross
namespace FibFrame.Gates

theorem indexSharedSixNegativeLabels_charged {p e d n : ℕ} (h : IndexRootParameters p e d)
    (he : e=(Nat.fib d).factorization p) (P : IndexPivotData) (hp : ¬p ∣ P.c.natAbs)
    (hd : 400 < d) (i : IndexCellNumber n) (a : IndexLabel) (ha : a ∈ indexSharedSixNegativeLabels n d i) :
    IndexCharged (indexCells n) i p e d a := by
  obtain ⟨t,ht,hi,rfl⟩ := mem_indexSharedSixNegativeLabels.mp ha
  obtain ⟨hw,hPhase,hLo,_⟩ := indexSharedSixNegative_point ht
  exact indexSharedSix_negative_charge h he P hp hd _ hw hPhase hLo hi

theorem indexSharedSixNegativeLabels_separated {n d : ℕ} (i : IndexCellNumber n)
    (a b : IndexLabel) (ha : a ∈ indexSharedSixNegativeLabels n d i)
    (hb : b ∈ indexSharedSixNegativeLabels n d i) (hne : a ≠ b) : indexLabelSeparated d a b := by
  obtain ⟨t,ht,hi,rfl⟩ := mem_indexSharedSixNegativeLabels.mp ha
  obtain ⟨u,hu,hj,rfl⟩ := mem_indexSharedSixNegativeLabels.mp hb
  have hw := (indexSharedSixNegative_point ht).2.2.1
  have hv := (indexSharedSixNegative_point hu).2.2.1
  have hspan := congrArg indexSpan (hi.symm.trans hj)
  rw [indexSharedSix_span d _ (by omega),indexSharedSix_span d _ (by omega)] at hspan
  exact (hne (Prod.ext (by omega) rfl)).elim

private theorem indexSharedSix_negative_old_distinct (f : IndexFamily) {d : ℕ} (hd : 0 < d)
    (w v : ℤ) (hv : f.parity v) (h₁ : 12*w < 8*(d:ℤ))
    (he : indexSharedSixCell d w = f.chargeCell d v) :
    ¬(2*(d:ℤ)) ∣ w-v := by
  have hsign : (f.chargeCell d v).1.positive = false := by rw [← he]; rfl
  have hneg : 12*v < f.right*d := by
    by_contra hn
    have hh := f.posCell_sign d v
    simp [IndexFamily.chargeCell,hn,hh] at hsign
  have hc : indexSharedSixCell d w = f.negCell d v := by
    simpa only [IndexFamily.chargeCell,hneg,ite_true] using he
  have hh := congrArg indexSpan hc
  rw [indexSharedSix_span d w h₁,indexSpan_negCell f d v hneg hv] at hh
  have hm : Mode.sixNeg = f.negMode := congrArg Prod.fst hc
  cases f <;> simp only [IndexFamily.right,IndexFamily.negMode] at hh hm <;> try contradiction
  exact indexNoRankBetween d (-1) (w-v) (by omega) (by omega) (by omega)

theorem indexSharedSixNegativeLabels_front {n d : ℕ} (hd : 0 < d) (i : IndexCellNumber n)
    (a b : IndexLabel) (ha : a ∈ indexSharedSixNegativeLabels n d i) (hb : b ∈ indexFrontFirst n d i) :
    ¬(2*(d:ℤ)) ∣ a.1-b.1 := by
  obtain ⟨t,ht,hi,rfl⟩ := mem_indexSharedSixNegativeLabels.mp ha
  have hw := (indexSharedSixNegative_point ht).2.2.1
  have hm : (indexCells n i).1 = .sixNeg := by rw [hi]; rfl
  rcases Finset.mem_union.mp hb with hb|hb
  · rcases Finset.mem_union.mp hb with hb|hb
    · rcases Finset.mem_union.mp hb with hb|hb
      · obtain ⟨f,u,s,hu,hs,hj,rfl⟩ := mem_indexLabels.mp hb
        exact indexSharedSix_negative_old_distinct f hd _ _ (f.label_parity u) (by omega) (hi.symm.trans hj)
      · obtain ⟨f,u,s,hu,hj,rfl⟩ := mem_indexPlusLabels.mp hb
        have eq : Mode.sixNeg = Mode.sixPos := congrArg Prod.fst (hi.symm.trans hj)
        contradiction
    · obtain ⟨f,u,s,hu,hs,hj,rfl⟩ := mem_indexPlusMiddleLabels.mp hb
      have eq : Mode.sixNeg = Mode.eightNeg := congrArg Prod.fst (hi.symm.trans hj)
      contradiction
  · have eq := hm.symm.trans (indexFrontLateLabels_mode hb)
    contradiction

theorem indexSharedSixNegativeLabels_front_disjoint {n d : ℕ} (hd : 0 < d) (i : IndexCellNumber n) :
    Disjoint (indexSharedSixNegativeLabels n d i) (indexFrontFirst n d i) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  exact indexSharedSixNegativeLabels_front hd i a a ha hb (by rw [sub_self]; exact dvd_zero _)


def indexSharedSixFullLabels (n d : ℕ) (i : IndexCellNumber n) : Finset IndexLabel :=
  indexSharedSixLabels n d i ∪ indexSharedSixNegativeLabels n d i

private theorem indexSharedSixWindows_cross {n d : ℕ} (i : IndexCellNumber n)
    (a b : IndexLabel) (ha : a ∈ indexSharedSixLabels n d i)
    (hb : b ∈ indexSharedSixNegativeLabels n d i) : False := by
  obtain ⟨t,ht,hi,rfl⟩ := mem_indexSharedSixLabels.mp ha
  obtain ⟨u,hu,hj,rfl⟩ := mem_indexSharedSixNegativeLabels.mp hb
  have ht₁ := (indexSharedSix_point ht).2.2.1
  have ht₂ := (indexSharedSix_point ht).2.2.2.1
  have hu₁ := (indexSharedSixNegative_point hu).2.2.1
  have hspan := congrArg indexSpan (hi.symm.trans hj)
  rw [indexSharedSix_span d _ (by omega),indexSharedSix_span d _ (by omega)] at hspan
  omega

theorem indexSharedSixFullLabels_charged {p e d n : ℕ} (h : IndexRootParameters p e d)
    (he : e=(Nat.fib d).factorization p) (P : IndexPivotData) (hp : ¬p ∣ P.c.natAbs)
    (hd : 400 < d) (i : IndexCellNumber n) (a : IndexLabel) (ha : a ∈ indexSharedSixFullLabels n d i) :
    IndexCharged (indexCells n) i p e d a := by
  rcases Finset.mem_union.mp ha with ha|ha
  · exact indexSharedSixLabels_charged h he P hp hd i a ha
  · exact indexSharedSixNegativeLabels_charged h he P hp hd i a ha

theorem indexSharedSixFullLabels_separated {n d : ℕ} (i : IndexCellNumber n)
    (a b : IndexLabel) (ha : a ∈ indexSharedSixFullLabels n d i)
    (hb : b ∈ indexSharedSixFullLabels n d i) (hne : a ≠ b) : indexLabelSeparated d a b := by
  rcases Finset.mem_union.mp ha with ha|ha <;> rcases Finset.mem_union.mp hb with hb|hb
  · exact indexSharedSixLabels_separated i a b ha hb hne
  · exact (indexSharedSixWindows_cross i a b ha hb).elim
  · exact (indexSharedSixWindows_cross i b a hb ha).elim
  · exact indexSharedSixNegativeLabels_separated i a b ha hb hne

theorem indexSharedSixFullLabels_front {n d : ℕ} (hd : 0 < d) (i : IndexCellNumber n)
    (a b : IndexLabel) (ha : a ∈ indexSharedSixFullLabels n d i) (hb : b ∈ indexFrontFirst n d i) :
    ¬(2*(d:ℤ)) ∣ a.1-b.1 := by
  rcases Finset.mem_union.mp ha with ha|ha
  · exact indexSharedSixLabels_front hd i a b ha hb
  · exact indexSharedSixNegativeLabels_front hd i a b ha hb

theorem indexSharedSixFullLabels_front_disjoint {n d : ℕ} (hd : 0 < d) (i : IndexCellNumber n) :
    Disjoint (indexSharedSixFullLabels n d i) (indexFrontFirst n d i) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  exact indexSharedSixFullLabels_front hd i a a ha hb (by rw [sub_self]; exact dvd_zero _)

theorem indexSharedSixFullCount_lower (n d : ℕ) :
    (1/2:ℝ)*(rankRamp ((Numeric.e:ℝ)+Numeric.u) 3 n d-rankRamp Numeric.u 8 n d)-4 ≤
      ((∑ i, (indexSharedSixFullLabels n d i).card : ℕ):ℝ) := by
  have h (i : IndexCellNumber n) :
      (indexSharedSixFullLabels n d i).card =
        (indexSharedSixLabels n d i).card+(indexSharedSixNegativeLabels n d i).card := by
    apply Finset.card_union_of_disjoint
    rw [Finset.disjoint_left]
    exact fun a ha hb => indexSharedSixWindows_cross i a a ha hb
  simp_rw [h,Finset.sum_add_distrib,Nat.cast_add]
  linarith only [indexSharedSixCount_lower n d,indexSharedSixNegativeCount_lower n d]


end FibFrame.Gates
