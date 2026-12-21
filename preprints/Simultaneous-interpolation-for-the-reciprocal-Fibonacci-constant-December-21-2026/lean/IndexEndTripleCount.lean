module

public import IndexEndWideLabels
public import IndexTailEight

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing FibonacciMassCross
namespace FibFrame.Gates

def indexEndTripleLabels (n d : ℕ) (i : IndexCellNumber n) : Finset IndexLabel := by
  classical
  exact (indexEndWideLabels n d i).filter (fun a => indexTailEightPhase d a.1 a.2 ∧ 12*a.1+24 ≤ 8*(d:ℤ))

theorem indexEndTripleLabels_subset (n d : ℕ) (i : IndexCellNumber n) :
    indexEndTripleLabels n d i ⊆ indexEndWideLabels n d i := by
  classical
  exact Finset.filter_subset _ _

theorem indexEndTripleLabels_conditions {n d : ℕ} {i : IndexCellNumber n} {w : ℤ} {s : Bool}
    (h : (w,s) ∈ indexEndTripleLabels n d i) :
    indexTailEightPhase d w s ∧ 12*w+24 ≤ 8*(d:ℤ) ∧
      indexCells n i = IndexFamily.fifth.negCell d w := by
  classical
  obtain ⟨hh,hp,hl⟩ := Finset.mem_filter.mp h
  exact ⟨hp,hl,(indexEndWideLabels_conditions hh).1⟩

def indexEndTripleHi (d : ℕ) : ℝ := (8:ℝ)*d/12-4
def indexEndTripleSlots (n d : ℕ) := Finset.Icc ⌈indexEndWideLo n d/4⌉ ⌊indexEndTripleHi d/4⌋

def indexEndTriplePoint (d : ℕ) (t : ℤ) (s : Bool) : IndexLabel :=
  (4*t+(if d%2=0 ∨ s=true then 2 else 0),s)

private theorem indexEndTriple_count_phase (d : ℕ) (t : ℤ) (s : Bool) :
    indexTailEightPhase d (indexEndTriplePoint d t s).1 s := by
  by_cases h : d%2=0
  · exact Or.inl ⟨h,by simp [indexEndTriplePoint,h]⟩
  · have h' : d%2=1 := by omega
    cases s <;> simp [indexEndTriplePoint,indexTailEightPhase,h']

private theorem indexEndTriple_geom {n d : ℕ} {t : ℤ} (ht : t ∈ indexEndTripleSlots n d) (s : Bool) :
    ∃ u : ℤ, IndexFamily.fifth.label u = (indexEndTriplePoint d t s).1 ∧
      u ∈ IndexFamily.fifth.slots n d ∧ 12*(indexEndTriplePoint d t s).1+24 ≤ 8*(d:ℤ) ∧
      ((indexEndTriplePoint d t s).1:ℝ) ≤ IndexFamily.fourth.windowHi n d := by
  rw [indexEndTripleSlots,Finset.mem_Icc,Int.ceil_le,Int.le_floor] at ht
  let w := (indexEndTriplePoint d t s).1
  have hw : w=4*t ∨ w=4*t+2 := by
    dsimp [w,indexEndTriplePoint]
    split <;> omega
  have hl : (24:ℝ)*d/12-2*(Numeric.v:ℝ)*n+2 ≤ 4*(t:ℝ) := by
    unfold indexEndWideLo at ht
    linarith only [ht.1]
  have hr : 4*(t:ℝ) ≤ (8:ℝ)*d/12-4 := by
    unfold indexEndTripleHi at ht
    linarith only [ht.2]
  have hhi : 12*w+24 ≤ 8*(d:ℤ) := by
    have h' : 12*(4*t)+48 ≤ 8*(d:ℤ) := by
      exact_mod_cast (show 12*(4*(t:ℝ))+48 ≤ 8*(d:ℝ) by linarith only [hr])
    omega
  have he : IndexFamily.fifth.label (w/2) = w := by
    simp [IndexFamily.label,IndexFamily.period,IndexFamily.phase]
    omega
  have ha : 0 ≤ (Numeric.a:ℝ) := by norm_num [Numeric.a]
  have han : 0 ≤ (2:ℝ)*(Numeric.a:ℝ)*n := mul_nonneg (mul_nonneg (by norm_num) ha) (by positivity)
  have hcap : (w:ℝ) ≤ IndexFamily.fourth.windowHi n d := by
    simp only [IndexFamily.windowHi,IndexFamily.left,IndexFamily.posMode,Mode.cutoff,Int.cast_ofNat]
    rcases hw with hw|hw <;> rw [hw] <;> push_cast <;> linarith only [hr,han,Nat.cast_nonneg (α:=ℝ) d]
  refine ⟨w/2,he,IndexFamily.mem_slots.mpr ?_,hhi,hcap⟩
  rw [he]
  refine ⟨?_,?_,?_⟩
  · simp only [IndexFamily.windowLo,IndexFamily.right,IndexFamily.negMode,Mode.cutoff,Int.cast_ofNat]
    rcases hw with hw|hw <;> rw [hw] <;> push_cast <;> linarith only [hl]
  · simp only [IndexFamily.windowHi,IndexFamily.left,IndexFamily.posMode,Mode.cutoff,Int.cast_ofNat]
    rcases hw with hw|hw <;> rw [hw] <;> push_cast <;> linarith only [hr,han,Nat.cast_nonneg (α:=ℝ) d]
  · unfold IndexFamily.guard
    simp only [IndexFamily.left,IndexFamily.right]
    exact ⟨Or.inl (by omega),Or.inl (by omega)⟩

def indexEndTripleAssign (d : ℕ) (a : ℤ × Bool) : Cell × IndexLabel :=
  (IndexFamily.fifth.negCell d (indexEndTriplePoint d a.1 a.2).1,indexEndTriplePoint d a.1 a.2)

theorem indexEndTripleLabelCount_ge (n d : ℕ) (hd : 400 < d) :
    2*(indexEndTripleSlots n d).card ≤ ∑ i, (indexEndTripleLabels n d i).card := by
  classical
  let S := ((indexEndTripleSlots n d).product (Finset.univ : Finset (Bool))).image (indexEndTripleAssign d)
  have hS : (S : Set (Cell × IndexLabel)).MapsTo Prod.fst (cells n : Set Cell) := by
    intro a ha
    obtain ⟨⟨t,k⟩,hs,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨u,he,hu,hhi,hcap⟩ := indexEndTriple_geom (t:=t) (Finset.mem_product.mp hs).1 k
    have hc := indexChargeCell_mem IndexFamily.fifth (show 0<d by omega) hu
    rw [he,IndexFamily.chargeCell,ite_eq_left] at hc
    · exact hc
    · simp only [IndexFamily.right]
      omega
  have hinj : Function.Injective (indexEndTripleAssign d) := by
    rintro ⟨t,k⟩ ⟨u,j⟩ he
    have h₁ := congrArg (fun z : Cell × IndexLabel => z.2.1) he
    have h₂ := congrArg (fun z : Cell × IndexLabel => z.2.2) he
    change k=j at h₂
    subst j
    dsimp [indexEndTripleAssign,indexEndTriplePoint] at h₁
    exact Prod.ext (by omega) rfl
  have hcard : S.card = 2*(indexEndTripleSlots n d).card := by
    rw [show S = _ from rfl,Finset.card_image_of_injective _ hinj]
    simp [Finset.card_product,Nat.mul_comm]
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
    obtain ⟨u,he,hu,hhi,hcap⟩ := indexEndTriple_geom (t:=t) (Finset.mem_product.mp ht).1 s
    change IndexFamily.fifth.negCell d (indexEndTriplePoint d t s).1 = indexCells n i at hCell
    change indexEndTriplePoint d t s ∈ indexEndTripleLabels n d i
    apply Finset.mem_filter.mpr
    refine ⟨?_,indexEndTriple_count_phase d t s,hhi⟩
    apply Finset.mem_filter.mpr
    have hp := indexEndTriple_count_phase d t s
    have hPhase : (indexEndTriplePoint d t s).1%4=2 ∨
        (indexEndTriplePoint d t s).1%4=0 ∧ s=false := by
      rcases hp with h|⟨_,h|h⟩
      · exact Or.inl h.2
      · exact Or.inr h
      · exact Or.inl h.1
    refine ⟨?_,hCell.symm,hPhase,by omega,Or.inl (by omega),hcap⟩
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (mem_indexLabels.mpr
      ⟨.fifth,u,(indexEndTriplePoint d t s).2,hu,by simp [IndexFamily.signs],by
        rw [he,IndexFamily.chargeCell,ite_eq_left]
        · exact hCell.symm
        · simp only [IndexFamily.right]
          omega,by rw [he]⟩))))

theorem indexEndTriple_slots_lower (n d : ℕ) :
    (1/2:ℝ)*rankRamp Numeric.v (3/2) n d - 3 ≤ (indexEndTripleSlots n d).card := by
  let a := indexEndWideLo n d/4
  let b := indexEndTripleHi d/4
  let x := (n:ℝ)*(Numeric.v:ℝ)-2*(d:ℝ)/3
  have h₁ := Int.ceil_lt_add_one a
  have h₂ := Int.sub_one_lt_floor b
  have h₃ : (⌊b⌋+1-⌈a⌉:ℤ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℤ) := by omega
  have h₄ : (⌊b⌋:ℝ)+1-(⌈a⌉:ℝ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℝ) := by exact_mod_cast h₃
  have hh : b-a = (1/2:ℝ)*x-3/2 := by unfold a b indexEndWideLo indexEndTripleHi x; ring
  change (1/2:ℝ)*max 0 ((n:ℝ)*(Numeric.v:ℝ)-(d:ℝ)/(3/2))-3 ≤
    ((Finset.Icc ⌈a⌉ ⌊b⌋).card:ℝ)
  rw [show (n:ℝ)*(Numeric.v:ℝ)-(d:ℝ)/(3/2)=x by unfold x; ring,Int.card_Icc]
  rcases le_or_gt x 0 with h|h
  · rw [max_eq_left h]
    exact le_trans (by norm_num : (1/2:ℝ)*0-3 ≤ 0) (Nat.cast_nonneg _)
  · rw [max_eq_right h.le]
    linarith only [h₁,h₂,h₄,hh]

theorem indexEndTripleCount_lower (n d : ℕ) (hd : 400 < d) :
    rankRamp Numeric.v (3/2) n d - 6 ≤ ((∑ i, (indexEndTripleLabels n d i).card : ℕ):ℝ) := by
  have h : 2*((indexEndTripleSlots n d).card:ℝ) ≤ ((∑ i,(indexEndTripleLabels n d i).card : ℕ):ℝ) := by
    exact_mod_cast indexEndTripleLabelCount_ge n d hd
  linarith only [h,indexEndTriple_slots_lower n d]

end FibFrame.Gates
