module

public import IndexPlusMiddleCredit

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing FibonacciMassCross
open scoped BigOperators
namespace FibFrame.Gates

def indexTailLabelGuard (d : ℕ) (w : ℤ) : Prop :=
  12*w+24 ≤ 8*(d:ℤ) ∨ 8*(d:ℤ)+24 ≤ 12*w

instance (d : ℕ) (w : ℤ) : Decidable (indexTailLabelGuard d w) := by
  unfold indexTailLabelGuard
  infer_instance

def indexTailLabelConditions (n d : ℕ) (i : IndexCellNumber n) (a : IndexLabel) : Prop :=
  indexCells n i = IndexFamily.fourth.negCell d a.1 ∧ a.2 = true ∧ a.1%4=0 ∧
  12*a.1+24 ≤ 9*(d:ℤ) ∧ indexTailLabelGuard d a.1 ∧
  (a.1:ℝ) ≤ (8:ℝ)*d/12+2*(Mode.sixOther.cutoff:ℝ)*n

def indexTailLabels (n d : ℕ) (i : IndexCellNumber n) : Finset IndexLabel := by
  classical
  exact (indexMiddleLabels n d i).filter (indexTailLabelConditions n d i)

theorem indexTailLabels_subset (n d : ℕ) (i : IndexCellNumber n) :
    indexTailLabels n d i ⊆ indexMiddleLabels n d i := by
  classical
  exact Finset.filter_subset _ _

theorem indexTailLabels_conditions {n d : ℕ} {i : IndexCellNumber n} {w : ℤ} {s : Bool}
    (h : (w,s) ∈ indexTailLabels n d i) :
    indexCells n i = IndexFamily.fourth.negCell d w ∧ s=true ∧ w%4=0 ∧
    12*w+24 ≤ 9*(d:ℤ) ∧ (12*w+24 ≤ 8*(d:ℤ) ∨ 8*(d:ℤ)+24 ≤ 12*w) ∧
    (w:ℝ) ≤ (8:ℝ)*d/12+2*(Mode.sixOther.cutoff:ℝ)*n := by
  classical
  exact (Finset.mem_filter.mp h).2

def indexTailLo (n d : ℕ) : ℝ := (16:ℝ)*d/12-2*(Numeric.e:ℝ)*n+2
def indexTailHi (d : ℕ) : ℝ := (9:ℝ)*d/12-2
def indexTailRawSlots (n d : ℕ) : Finset ℤ := Finset.Icc ⌈indexTailLo n d/4⌉ ⌊indexTailHi d/4⌋
def indexTailSlots (n d : ℕ) : Finset ℤ := (indexTailRawSlots n d).filter (fun t => indexTailLabelGuard d (4*t))

private theorem indexTail_label (t : ℤ) : IndexFamily.fourth.label t = 4*t := by
  simp [IndexFamily.label,IndexFamily.period,IndexFamily.phase]

private theorem indexTail_slots_geometry {n d : ℕ} {t : ℤ} (ht : t ∈ indexTailSlots n d) :
    t ∈ IndexFamily.fourth.slots n d ∧ 12*(4*t)+24 ≤ 9*(d:ℤ) ∧
    indexTailLabelGuard d (4*t) ∧ (4*(t:ℝ)) ≤ (8:ℝ)*d/12+2*(Mode.sixOther.cutoff:ℝ)*n := by
  obtain ⟨hr,hg⟩ := Finset.mem_filter.mp ht
  rw [indexTailRawSlots,Finset.mem_Icc,Int.ceil_le,Int.le_floor] at hr
  have hl : (16:ℝ)*d/12-2*(Numeric.e:ℝ)*n+2 ≤ 4*(t:ℝ) := by
    have hh := hr.1
    unfold indexTailLo at hh
    linarith only [hh]
  have hh : 4*(t:ℝ) ≤ (9:ℝ)*d/12-2 := by
    have hh := hr.2
    unfold indexTailHi at hh
    linarith only [hh]
  have hhi : 12*(4*t)+24 ≤ 9*(d:ℤ) := by
    exact_mod_cast (show 12*(4*(t:ℝ))+24 ≤ 9*(d:ℝ) by linarith only [hh])
  refine ⟨IndexFamily.mem_slots.mpr ?_,hhi,hg,?_⟩
  · rw [indexTail_label]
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
    have he : 2*(Numeric.e:ℝ) ≤ 14*(Numeric.i:ℝ) := by norm_num [Numeric.e,Numeric.i]
    have hen := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) n)
    linarith only [hl,hh,hen]

private theorem indexTail_slot_cell {n d : ℕ} (hd : 400 < d) {t : ℤ} (ht : t ∈ indexTailSlots n d) :
    IndexFamily.fourth.negCell d (4*t) ∈ cells n := by
  obtain ⟨hs,hroom,_,_⟩ := indexTail_slots_geometry ht
  have hc := indexChargeCell_mem IndexFamily.fourth (show 0<d by omega) hs
  rw [indexTail_label,IndexFamily.chargeCell,ite_eq_left] at hc
  · exact hc
  · simp only [IndexFamily.right]
    omega

private theorem indexTail_slot_mem {n d : ℕ} {t : ℤ} (ht : t ∈ indexTailSlots n d)
    (i : IndexCellNumber n) (hi : indexCells n i = IndexFamily.fourth.negCell d (4*t)) :
    (4*t,true) ∈ indexTailLabels n d i := by
  classical
  obtain ⟨hs,hroom,hg,hcap⟩ := indexTail_slots_geometry ht
  apply Finset.mem_filter.mpr
  refine ⟨?_,hi,rfl,by omega,hroom,hg,?_⟩
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (mem_indexLabels.mpr
      ⟨.fourth,t,true,hs,by simp [IndexFamily.signs],by
        rw [hi,indexTail_label,IndexFamily.chargeCell,ite_eq_left]
        simp only [IndexFamily.right]
        omega,by rw [indexTail_label]⟩))))
  · exact_mod_cast hcap

def indexTailCountAssign (d : ℕ) (t : ℤ) : Cell × IndexLabel :=
  (IndexFamily.fourth.negCell d (4*t),(4*t,true))

theorem indexTailLabelCount_ge (n d : ℕ) (hd : 400 < d) :
    (indexTailSlots n d).card ≤ ∑ i, (indexTailLabels n d i).card := by
  classical
  let S := (indexTailSlots n d).image (indexTailCountAssign d)
  have hS : (S : Set (Cell × IndexLabel)).MapsTo Prod.fst (cells n : Set Cell) := by
    intro a ha
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp ha
    exact indexTail_slot_cell hd ht
  have hinj : Function.Injective (indexTailCountAssign d) := by
    intro t u hh
    have he := congrArg (fun z : Cell × IndexLabel => z.2.1) hh
    change 4*t=4*u at he
    omega
  have hcard : S.card = (indexTailSlots n d).card := Finset.card_image_of_injective _ hinj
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
    exact indexTail_slot_mem ht i hCell.symm

private theorem indexTail_bad_card (n d : ℕ) :
    ((indexTailRawSlots n d).filter (fun t => ¬ indexTailLabelGuard d (4*t))).card ≤ 3 := by
  let q := (8*(d:ℤ))/48
  apply le_trans (Finset.card_le_card (t:=Finset.Icc (q-1) (q+1)) ?_)
  · rw [Int.card_Icc]
    omega
  · intro t ht
    have hn := (Finset.mem_filter.mp ht).2
    unfold indexTailLabelGuard at hn
    rw [Finset.mem_Icc]
    dsimp [q]
    omega

theorem indexTail_slots_lower (n d : ℕ) :
    (1/2:ℝ)*rankRamp Numeric.e (24/7) n d - 5 ≤ (indexTailSlots n d).card := by
  let a := indexTailLo n d/4
  let b := indexTailHi d/4
  let x := (n:ℝ)*(Numeric.e:ℝ)-(d:ℝ)/(24/7)
  have h₁ := Int.ceil_lt_add_one a
  have h₂ := Int.sub_one_lt_floor b
  have h₃ : (⌊b⌋+1-⌈a⌉:ℤ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℤ) := by omega
  have h₄ : (⌊b⌋:ℝ)+1-(⌈a⌉:ℝ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℝ) := by exact_mod_cast h₃
  have hh : b-a = (1/2:ℝ)*x-1 := by unfold a b indexTailLo indexTailHi x; ring
  have hR : (1/2:ℝ)*max 0 x-2 ≤ (indexTailRawSlots n d).card := by
    change _ ≤ ((Finset.Icc ⌈a⌉ ⌊b⌋).card:ℝ)
    rw [Int.card_Icc]
    rcases le_or_gt x 0 with h|h
    · rw [max_eq_left h]
      exact le_trans (by norm_num : (1/2:ℝ)*0-2 ≤ 0) (Nat.cast_nonneg _)
    · rw [max_eq_right h.le]
      linarith only [h₁,h₂,h₄,hh]
  let T := (indexTailRawSlots n d).filter (fun t => ¬ indexTailLabelGuard d (4*t))
  have hT : (T.card:ℝ) ≤ 3 := by exact_mod_cast indexTail_bad_card n d
  have hs : (indexTailSlots n d).card + T.card = (indexTailRawSlots n d).card :=
    Finset.card_filter_add_card_filter_not (s:=indexTailRawSlots n d) _
  have hs' : ((indexTailSlots n d).card:ℝ)+T.card = (indexTailRawSlots n d).card := by exact_mod_cast hs
  change (1/2:ℝ)*max 0 x-5 ≤ _
  linarith only [hT,hR,hs']

theorem indexTailCount_lower (n d : ℕ) (hd : 400 < d) :
    (1/2:ℝ)*rankRamp Numeric.e (24/7) n d - 5 ≤ ((∑ i, (indexTailLabels n d i).card : ℕ):ℝ) := by
  exact (indexTail_slots_lower n d).trans (by exact_mod_cast indexTailLabelCount_ge n d hd)

end FibFrame.Gates
