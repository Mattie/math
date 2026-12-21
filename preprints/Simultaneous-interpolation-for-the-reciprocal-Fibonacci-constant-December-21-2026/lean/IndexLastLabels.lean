module

public import IndexWideMerge
public import IndexTailEight

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing FibonacciMassCross
namespace FibFrame.Gates

/-- The fifth-family target and its strict negative cutoff in doubled labels. -/
def indexLastWindow (n d : ℕ) (i : IndexCellNumber n) (a : IndexLabel) : Prop :=
  indexCells n i = IndexFamily.fifth.negCell d a.1 ∧
    (2:ℝ)*d-2*(Numeric.v:ℝ)*n < (a.1:ℝ)

def indexLastDeepWindow (n d : ℕ) (i : IndexCellNumber n) (a : IndexLabel) : Prop :=
  indexLastWindow n d i a ∧ a.1%2=0 ∧ (a.1≤-2 ∨ 2≤a.1) ∧ 12*a.1+24≤3*(d:ℤ)

def indexLastSecondLabels (n d : ℕ) (i : IndexCellNumber n) : Finset IndexLabel := by
  classical
  exact (indexFrontFirst n d i).filter (fun a =>
    indexLastWindow n d i a ∧ a.1%4=0 ∧ a.2=true ∧ 12*a.1+24≤8*(d:ℤ))

def indexLastThirdLabels (n d : ℕ) (i : IndexCellNumber n) : Finset IndexLabel := by
  classical
  exact (indexFrontSecond n d i ∪ indexLastSecondLabels n d i).filter (fun a =>
    indexLastDeepWindow n d i a ∧ ¬indexTailEightPhase d a.1 a.2)

def indexLastFourthLabels (n d : ℕ) (i : IndexCellNumber n) : Finset IndexLabel := by
  classical
  exact (indexFrontThird n d i).filter (fun a =>
    indexLastDeepWindow n d i a ∧ indexTailEightPhase d a.1 a.2)

theorem indexLastSecondLabels_subset (n d : ℕ) (i : IndexCellNumber n) :
    indexLastSecondLabels n d i ⊆ indexFrontFirst n d i := by
  classical
  exact Finset.filter_subset _ _

theorem indexLastThirdLabels_subset (n d : ℕ) (i : IndexCellNumber n) :
    indexLastThirdLabels n d i ⊆ indexFrontSecond n d i ∪ indexLastSecondLabels n d i := by
  classical
  exact Finset.filter_subset _ _

theorem indexLastFourthLabels_subset (n d : ℕ) (i : IndexCellNumber n) :
    indexLastFourthLabels n d i ⊆ indexFrontThird n d i := by
  classical
  exact Finset.filter_subset _ _

theorem indexLastSecondLabels_conditions {n d : ℕ} {i : IndexCellNumber n} {w : ℤ} {s : Bool}
    (ha : (w,s) ∈ indexLastSecondLabels n d i) :
    indexCells n i = IndexFamily.fifth.negCell d w ∧ w%4=0 ∧ s=true ∧
      12*w+24≤8*(d:ℤ) ∧ (2:ℝ)*d-2*(Numeric.v:ℝ)*n < (w:ℝ) := by
  classical
  obtain ⟨_,hW,hw,hs,hh⟩ := Finset.mem_filter.mp ha
  exact ⟨hW.1,hw,hs,hh,hW.2⟩

private theorem indexLast_cap (n d : ℕ) (w : ℤ)
    (hVU : (Numeric.v:ℝ) ≤ 7*(Numeric.u:ℝ))
    (hl : (2:ℝ)*d-2*(Numeric.v:ℝ)*n < (w:ℝ)) (hh : 12*w+24≤3*(d:ℤ)) :
    (w:ℝ) ≤ 2*(Mode.onePos.cutoff:ℝ)*n := by
  change (w:ℝ) ≤ 2*(Numeric.u:ℝ)*n
  have htop : 12*(w:ℝ)+24≤3*(d:ℝ) := by exact_mod_cast hh
  have hnum := mul_le_mul_of_nonneg_right hVU (Nat.cast_nonneg (α:=ℝ) n)
  linarith only [hl,htop,hnum]

theorem indexLastThirdLabels_conditions {n d : ℕ} {i : IndexCellNumber n} {w : ℤ} {s : Bool}
    (hVU : (Numeric.v:ℝ) ≤ 7*(Numeric.u:ℝ)) (ha : (w,s) ∈ indexLastThirdLabels n d i) :
    indexCells n i = IndexFamily.fifth.negCell d w ∧ w%2=0 ∧ (w≤-2 ∨ 2≤w) ∧
       12*w+24≤3*(d:ℤ) ∧ ¬indexTailEightPhase d w s ∧ (w:ℝ) ≤ 2*(Mode.onePos.cutoff:ℝ)*n := by
  classical
  obtain ⟨_,hW,hPhase⟩ := Finset.mem_filter.mp ha
  obtain ⟨⟨hi,hlo⟩,hw,hAbs,hHi⟩ := hW
  exact ⟨hi,hw,hAbs,hHi,hPhase,indexLast_cap n d w hVU hlo hHi⟩

theorem indexLastFourthLabels_conditions {n d : ℕ} {i : IndexCellNumber n} {w : ℤ} {s : Bool}
    (hVU : (Numeric.v:ℝ) ≤ 7*(Numeric.u:ℝ)) (ha : (w,s) ∈ indexLastFourthLabels n d i) :
    indexCells n i = IndexFamily.fifth.negCell d w ∧ w%2=0 ∧ (w≤-2 ∨ 2≤w) ∧
       12*w+24≤3*(d:ℤ) ∧ indexTailEightPhase d w s ∧ (w:ℝ) ≤ 2*(Mode.onePos.cutoff:ℝ)*n := by
  classical
  obtain ⟨_,hW,hPhase⟩ := Finset.mem_filter.mp ha
  obtain ⟨⟨hi,hlo⟩,hw,hAbs,hHi⟩ := hW
  exact ⟨hi,hw,hAbs,hHi,hPhase,indexLast_cap n d w hVU hlo hHi⟩

theorem indexLastSecondLabels_mode {n d : ℕ} {i : IndexCellNumber n} {a : IndexLabel}
    (ha : a ∈ indexLastSecondLabels n d i) : (indexCells n i).1 = Mode.oneNeg := by
  rcases a with ⟨w,s⟩
  exact congrArg Prod.fst (indexLastSecondLabels_conditions ha).1

theorem indexLastThirdLabels_mode {n d : ℕ} {i : IndexCellNumber n} {a : IndexLabel}
    (ha : a ∈ indexLastThirdLabels n d i) : (indexCells n i).1 = Mode.oneNeg := by
  classical
  exact congrArg Prod.fst (Finset.mem_filter.mp ha).2.1.1.1

theorem indexLastFourthLabels_mode {n d : ℕ} {i : IndexCellNumber n} {a : IndexLabel}
    (ha : a ∈ indexLastFourthLabels n d i) : (indexCells n i).1 = Mode.oneNeg := by
  classical
  exact congrArg Prod.fst (Finset.mem_filter.mp ha).2.1.1.1

theorem indexLastSecondLabels_disjoint (n d : ℕ) (i : IndexCellNumber n) :
    Disjoint (indexLastSecondLabels n d i) (indexFrontSecond n d i) := by
  rw [Finset.disjoint_left]
  rintro ⟨w,s⟩ ha hb
  obtain ⟨hi,hw,hs,_,_⟩ := indexLastSecondLabels_conditions ha
  have hMode := indexLastSecondLabels_mode ha
  rcases Finset.mem_union.mp hb with hb|hb
  · rcases Finset.mem_union.mp hb with hb|hb
    · have h := indexTailJoined_mode hb
      simp [hMode] at h
    · obtain ⟨_,hPhase,_⟩ := indexEndWideLabels_conditions hb
      simp [hw,hs] at hPhase
  · have h := indexFrontTwoLabels_mode (indexFrontDoubleLabels_subset n d i hb)
    simp [hMode] at h

theorem indexLastThirdLabels_disjoint (n d : ℕ) (i : IndexCellNumber n) :
    Disjoint (indexLastThirdLabels n d i) (indexFrontThird n d i) := by
  classical
  rw [Finset.disjoint_left]
  rintro ⟨w,s⟩ ha hb
  have hMode := indexLastThirdLabels_mode ha
  rcases Finset.mem_union.mp hb with hb|hb
  · have h := indexTailJoined_mode (indexThird_in_tail n d i hb)
    simp [hMode] at h
  · exact (Finset.mem_filter.mp ha).2.2 (indexEndTripleLabels_conditions hb).1

theorem indexLast_phase_endWide {d : ℕ} {w : ℤ} {s : Bool}
    (h : indexTailEightPhase d w s) : w%4=2 ∨ w%4=0 ∧ s=false := by
  unfold indexTailEightPhase at h
  rcases h with h|⟨_,h|h⟩
  · exact Or.inl h.2
  · exact Or.inr h
  · exact Or.inl h.1

theorem indexLast_endWide_mem {n d : ℕ} {i : IndexCellNumber n} {w : ℤ} {s : Bool}
    (ha : (w,s) ∈ indexFrontFirst n d i) (hW : indexLastDeepWindow n d i (w,s))
    (hPhase : w%4=2 ∨ w%4=0 ∧ s=false) : (w,s) ∈ indexEndWideLabels n d i := by
  classical
  obtain ⟨⟨hi,_⟩,_,_,hHi⟩ := hW
  have hMid : (w,s) ∈ indexMiddleLabels n d i := by
    rcases Finset.mem_union.mp ha with ha|ha
    · exact ha
    · have h := indexFrontLateLabels_mode ha
      rw [hi] at h
      contradiction
  apply Finset.mem_filter.mpr
  refine ⟨hMid,hi,hPhase,by omega,Or.inl (by omega),?_⟩
  have htop : 12*(w:ℝ)+24≤3*(d:ℝ) := by exact_mod_cast hHi
  have hA : (0:ℝ) ≤ 2*(Numeric.a:ℝ)*n := by
    have ha : 0 ≤ (Numeric.a:ℝ) := by norm_num [Numeric.a]
    positivity
  simp only [IndexFamily.windowHi,IndexFamily.left,IndexFamily.posMode,Mode.cutoff,Int.cast_ofNat]
  linarith only [htop,hA,Nat.cast_nonneg (α:=ℝ) d]

theorem indexLastThirdLabels_mem {n d : ℕ} {i : IndexCellNumber n} {w : ℤ} {s : Bool}
    (ha : (w,s) ∈ indexFrontFirst n d i) (hW : indexLastDeepWindow n d i (w,s))
    (hPhase : ¬indexTailEightPhase d w s) : (w,s) ∈ indexLastThirdLabels n d i := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨?_,hW,hPhase⟩
  have hW0 := hW
  obtain ⟨hBase,hw,_,hHi⟩ := hW0
  rcases (show w%4=2 ∨ w%4=0 by omega) with h|h
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
      (Or.inr (indexLast_endWide_mem ha hW (Or.inl h)))))))
  · cases s
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inr (indexLast_endWide_mem ha hW (Or.inr ⟨h,rfl⟩)))))))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨ha,hBase,h,rfl,by omega⟩))

theorem indexLastFourthLabels_mem {n d : ℕ} {i : IndexCellNumber n} {w : ℤ} {s : Bool}
    (ha : (w,s) ∈ indexFrontFirst n d i) (hW : indexLastDeepWindow n d i (w,s))
    (hPhase : indexTailEightPhase d w s) : (w,s) ∈ indexLastFourthLabels n d i := by
  classical
  have hHi := hW.2.2.2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ?_)),hW,hPhase⟩
  exact ⟨indexLast_endWide_mem ha hW (indexLast_phase_endWide hPhase),hPhase,by omega⟩


end FibFrame.Gates
