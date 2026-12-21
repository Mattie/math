module

public import IndexWideMerge

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing FibonacciMassCross
namespace FibFrame.Gates

def indexDeepSixConditions (n d : ℕ) (a : IndexLabel) : Prop :=
  (a.1 ≤ -2 ∨ 2 ≤ a.1) ∧ 12*a.1+24 ≤ 3*(d:ℤ) ∧
    (a.1:ℝ) ≤ 2*(Mode.onePos.cutoff:ℝ)*n

def indexDeepSixLabels (n d : ℕ) (i : IndexCellNumber n) : Finset IndexLabel := by
  classical
  exact (indexTailLabels n d i).filter (indexDeepSixConditions n d)

theorem indexDeepSixLabels_subset (n d : ℕ) (i : IndexCellNumber n) :
    indexDeepSixLabels n d i ⊆ indexTailLabels n d i := by
  classical
  exact Finset.filter_subset _ _

theorem indexDeepSix_in_frontSecond (n d : ℕ) (i : IndexCellNumber n) :
    indexDeepSixLabels n d i ⊆ indexFrontSecond n d i :=
  fun _ ha => Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
    (Or.inr (Finset.mem_union.mpr (Or.inl (indexDeepSixLabels_subset n d i ha))))))))

theorem indexDeepSixLabels_conditions {n d : ℕ} {i : IndexCellNumber n} {w : ℤ} {s : Bool}
    (ha : (w,s) ∈ indexDeepSixLabels n d i) :
    indexCells n i = IndexFamily.fourth.negCell d w ∧ s=true ∧ w%4=0 ∧
      (w ≤ -2 ∨ 2 ≤ w) ∧ 12*w+24 ≤ 3*(d:ℤ) ∧ (w:ℝ) ≤ 2*(Mode.onePos.cutoff:ℝ)*n := by
  classical
  obtain ⟨h,hlo,hhi,hcap⟩ := Finset.mem_filter.mp ha
  obtain ⟨hi,hs,hw,_⟩ := indexTailLabels_conditions h
  exact ⟨hi,hs,hw,hlo,hhi,hcap⟩

theorem indexDeepSixLabels_mode {n d : ℕ} {i : IndexCellNumber n} {a : IndexLabel}
    (ha : a ∈ indexDeepSixLabels n d i) : (indexCells n i).1 = Mode.sixNeg :=
  congrArg Prod.fst (indexDeepSixLabels_conditions ha).1

theorem indexDeepSix_disjoint_frontThird (n d : ℕ) (i : IndexCellNumber n) :
    Disjoint (indexDeepSixLabels n d i) (indexFrontThird n d i) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  have hM := indexDeepSixLabels_mode ha
  rcases Finset.mem_union.mp hb with hb|hb
  · rcases Finset.mem_union.mp hb with hb|hb
    · have eq : Mode.sixNeg = Mode.eightNeg := hM.symm.trans (congrArg Prod.fst (oddLabels_mem (Finset.mem_filter.mp hb).1).1)
      contradiction
    · have eq : Mode.sixNeg = Mode.eightNeg := hM.symm.trans (congrArg Prod.fst (oddLabels_mem (Finset.mem_filter.mp hb).1).1)
      contradiction
  · have eq : Mode.sixNeg = Mode.oneNeg := hM.symm.trans (congrArg Prod.fst (indexEndTripleLabels_conditions hb).2.2)
    contradiction

def indexDeepSixHi (d : ℕ) : ℝ := (3:ℝ)*d/12-2
def indexDeepSixRawSlots (n d : ℕ) : Finset ℤ := Finset.Icc ⌈indexTailLo n d/4⌉ ⌊indexDeepSixHi d/4⌋
def indexDeepSixSlots (n d : ℕ) : Finset ℤ := (indexDeepSixRawSlots n d).erase 0

private theorem indexDeepSix_label (t : ℤ) : IndexFamily.fourth.label t = 4*t := by
  simp [IndexFamily.label,IndexFamily.period,IndexFamily.phase]

private theorem indexDeepSix_slots_geometry {n d : ℕ} {t : ℤ} (ht : t ∈ indexDeepSixSlots n d) :
    t ∈ IndexFamily.fourth.slots n d ∧ indexDeepSixConditions n d (4*t,true) ∧
      (4*(t:ℝ)) ≤ (8:ℝ)*d/12+2*(Mode.sixOther.cutoff:ℝ)*n := by
  obtain ⟨h0,hr⟩ := Finset.mem_erase.mp ht
  rw [indexDeepSixRawSlots,Finset.mem_Icc,Int.ceil_le,Int.le_floor] at hr
  have hl : (16:ℝ)*d/12-2*(Numeric.e:ℝ)*n+2 ≤ 4*(t:ℝ) := by
    have hh := hr.1
    unfold indexTailLo at hh
    linarith only [hh]
  have hh : 4*(t:ℝ) ≤ (3:ℝ)*d/12-2 := by
    have hh := hr.2
    unfold indexDeepSixHi at hh
    linarith only [hh]
  have hhi : 12*(4*t)+24 ≤ 3*(d:ℤ) := by
    exact_mod_cast (show 12*(4*(t:ℝ))+24 ≤ 3*(d:ℝ) by linarith only [hh])
  have hCap : (4*(t:ℝ)) ≤ 2*(Mode.onePos.cutoff:ℝ)*n := by
    change 4*(t:ℝ) ≤ 2*(Numeric.u:ℝ)*n
    have hE : 3*(Numeric.e:ℝ) ≤ 13*(Numeric.u:ℝ) := by norm_num [Numeric.e,Numeric.u]
    have hn := mul_le_mul_of_nonneg_right hE (Nat.cast_nonneg (α:=ℝ) n)
    linarith only [hl,hh,hn]
  refine ⟨IndexFamily.mem_slots.mpr ?_,⟨by omega,hhi,by exact_mod_cast hCap⟩,?_⟩
  · rw [indexDeepSix_label]
    push_cast
    refine ⟨?_,?_,?_⟩
    · simp only [IndexFamily.windowLo,IndexFamily.right,IndexFamily.negMode,Mode.cutoff,Int.cast_ofNat]
      linarith only [hl]
    · simp only [IndexFamily.windowHi,IndexFamily.left,IndexFamily.posMode,Mode.cutoff,Int.cast_ofNat]
      have ha : 0 ≤ (Numeric.a:ℝ) := by norm_num [Numeric.a]
      have han : 0 ≤ (2:ℝ)*(Numeric.a:ℝ)*n := mul_nonneg (mul_nonneg (by norm_num) ha) (by positivity)
      linarith only [hh,han,Nat.cast_nonneg (α:=ℝ) d]
    · unfold IndexFamily.guard
      simp only [IndexFamily.left,IndexFamily.right]
      exact ⟨Or.inl (by omega),Or.inl (by omega)⟩
  · change _ ≤ (8:ℝ)*d/12+2*(Numeric.i:ℝ)*n
    have hi : 0 ≤ (Numeric.i:ℝ) := by norm_num [Numeric.i]
    have hin : 0 ≤ 2*(Numeric.i:ℝ)*n := by positivity
    linarith only [hh,hin,Nat.cast_nonneg (α:=ℝ) d]

private theorem indexDeepSix_slot_cell {n d : ℕ} (hd : 400 < d) {t : ℤ} (ht : t ∈ indexDeepSixSlots n d) :
    IndexFamily.fourth.negCell d (4*t) ∈ cells n := by
  obtain ⟨hs,⟨_,hroom,_⟩,_⟩ := indexDeepSix_slots_geometry ht
  have hc := indexChargeCell_mem IndexFamily.fourth (show 0<d by omega) hs
  rw [indexDeepSix_label,IndexFamily.chargeCell,ite_eq_left] at hc
  · exact hc
  · simp only [IndexFamily.right]
    omega

private theorem indexDeepSix_slot_mem {n d : ℕ} {t : ℤ} (ht : t ∈ indexDeepSixSlots n d)
    (i : IndexCellNumber n) (hi : indexCells n i = IndexFamily.fourth.negCell d (4*t)) :
    (4*t,true) ∈ indexDeepSixLabels n d i := by
  classical
  obtain ⟨hs,hDeep,hcap⟩ := indexDeepSix_slots_geometry ht
  have hh := hDeep.2.1
  change 12*(4*t)+24 ≤ 3*(d:ℤ) at hh
  apply Finset.mem_filter.mpr
  refine ⟨?_,hDeep⟩
  apply Finset.mem_filter.mpr
  refine ⟨?_,hi,rfl,by omega,by omega,Or.inl (by omega),by exact_mod_cast hcap⟩
  exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (mem_indexLabels.mpr
    ⟨.fourth,t,true,hs,by simp [IndexFamily.signs],by
      rw [hi,indexDeepSix_label,IndexFamily.chargeCell,ite_eq_left]
      simp only [IndexFamily.right]
      omega,by rw [indexDeepSix_label]⟩))))

def indexDeepSixAssign (d : ℕ) (t : ℤ) : Cell × IndexLabel :=
  (IndexFamily.fourth.negCell d (4*t),(4*t,true))

theorem indexDeepSixLabelCount_ge (n d : ℕ) (hd : 400 < d) :
    (indexDeepSixSlots n d).card ≤ ∑ i, (indexDeepSixLabels n d i).card := by
  classical
  let S := (indexDeepSixSlots n d).image (indexDeepSixAssign d)
  have hS : (S : Set (Cell × IndexLabel)).MapsTo Prod.fst (cells n : Set Cell) := by
    intro a ha
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp ha
    exact indexDeepSix_slot_cell hd ht
  have hinj : Function.Injective (indexDeepSixAssign d) := by
    intro t u hh
    have he := congrArg (fun z : Cell × IndexLabel => z.2.1) hh
    change 4*t=4*u at he
    omega
  have hcard : S.card = (indexDeepSixSlots n d).card := Finset.card_image_of_injective _ hinj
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
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp ha
    exact indexDeepSix_slot_mem ht i hCell.symm

theorem indexDeepSix_slots_lower (n d : ℕ) :
    (1/2:ℝ)*rankRamp Numeric.e (24/13) n d-3 ≤ (indexDeepSixSlots n d).card := by
  let a := indexTailLo n d/4
  let b := indexDeepSixHi d/4
  let x := (n:ℝ)*(Numeric.e:ℝ)-(d:ℝ)/(24/13)
  have h₁ := Int.ceil_lt_add_one a
  have h₂ := Int.sub_one_lt_floor b
  have h₃ : (⌊b⌋+1-⌈a⌉:ℤ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℤ) := by omega
  have h₄ : (⌊b⌋:ℝ)+1-(⌈a⌉:ℝ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℝ) := by exact_mod_cast h₃
  have hh : b-a = (1/2:ℝ)*x-1 := by unfold a b x indexTailLo indexDeepSixHi; ring
  have hR : (1/2:ℝ)*max 0 x-2 ≤ (indexDeepSixRawSlots n d).card := by
    change _ ≤ ((Finset.Icc ⌈a⌉ ⌊b⌋).card:ℝ)
    rw [Int.card_Icc]
    rcases le_or_gt x 0 with h|h
    · rw [max_eq_left h]
      exact le_trans (by norm_num : (1/2:ℝ)*0-2 ≤ 0) (Nat.cast_nonneg _)
    · rw [max_eq_right h.le]
      linarith only [h₁,h₂,h₄,hh]
  have hx : (indexDeepSixRawSlots n d).card ≤ (indexDeepSixSlots n d).card+1 := by
    unfold indexDeepSixSlots
    by_cases h0 : 0 ∈ indexDeepSixRawSlots n d
    · exact (Finset.card_erase_add_one h0).symm.le
    · rw [Finset.erase_eq_of_notMem h0]
      omega
  have hx' : ((indexDeepSixRawSlots n d).card:ℝ) ≤ (indexDeepSixSlots n d).card+1 := by exact_mod_cast hx
  change (1/2:ℝ)*max 0 x-3≤_
  linarith only [hR,hx']

theorem indexDeepSixCount_lower (n d : ℕ) (hd : 400 < d) :
    (1/2:ℝ)*rankRamp Numeric.e (24/13) n d-3 ≤ ((∑ i,(indexDeepSixLabels n d i).card : ℕ):ℝ) := by
  have h : ((indexDeepSixSlots n d).card:ℝ) ≤ ((∑ i,(indexDeepSixLabels n d i).card : ℕ):ℝ) := by
    exact_mod_cast indexDeepSixLabelCount_ge n d hd
  exact (indexDeepSix_slots_lower n d).trans h


end FibFrame.Gates
