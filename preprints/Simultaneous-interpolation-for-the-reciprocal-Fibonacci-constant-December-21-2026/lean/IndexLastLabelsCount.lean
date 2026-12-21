module

public import IndexLastLabels

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 350000
noncomputable section
open FibonacciMass FibonacciSpacing FibonacciMassCross
namespace FibFrame.Gates

private theorem indexLast_grid_family {n d : ℕ} {w : ℤ}
    (hw : w%2=0) (hl : (2:ℝ)*d-2*(Numeric.v:ℝ)*n < (w:ℝ))
    (hh : 12*w+24≤8*(d:ℤ)) :
    IndexFamily.fifth.label (w/2)=w ∧ w/2 ∈ IndexFamily.fifth.slots n d := by
  have he : IndexFamily.fifth.label (w/2)=w := by
    simp [IndexFamily.label,IndexFamily.period,IndexFamily.phase]
    omega
  have htop : 12*(w:ℝ)+24≤8*(d:ℝ) := by exact_mod_cast hh
  refine ⟨he,IndexFamily.mem_slots.mpr ?_⟩
  rw [he]
  refine ⟨?_,?_,?_⟩
  · simp only [IndexFamily.windowLo,IndexFamily.right,IndexFamily.negMode,Mode.cutoff,Int.cast_ofNat]
    linarith only [hl]
  · simp only [IndexFamily.windowHi,IndexFamily.left,IndexFamily.posMode,Mode.cutoff,Int.cast_ofNat]
    have ha : 0 ≤ (Numeric.a:ℝ) := by norm_num [Numeric.a]
    have han : 0 ≤ (2:ℝ)*(Numeric.a:ℝ)*n := by positivity
    linarith only [htop,han,Nat.cast_nonneg (α:=ℝ) d]
  · unfold IndexFamily.guard
    simp only [IndexFamily.left,IndexFamily.right]
    exact ⟨Or.inl (by omega),Or.inl (by omega)⟩

private theorem indexLast_grid_cell {n d : ℕ} {w : ℤ} (hd : 0 < d)
    (hw : w%2=0) (hl : (2:ℝ)*d-2*(Numeric.v:ℝ)*n < (w:ℝ))
    (hh : 12*w+24≤8*(d:ℤ)) :
    IndexFamily.fifth.negCell d w ∈ cells n := by
  obtain ⟨he,hs⟩ := indexLast_grid_family hw hl hh
  have hm := indexChargeCell_mem IndexFamily.fifth hd hs
  rw [he,IndexFamily.chargeCell,ite_eq_left] at hm
  · exact hm
  · simp only [IndexFamily.right]
    omega

private theorem indexLast_grid_first {n d : ℕ} {w : ℤ} {s : Bool} {i : IndexCellNumber n}
    (hi : indexCells n i = IndexFamily.fifth.negCell d w)
    (hw : w%2=0) (hl : (2:ℝ)*d-2*(Numeric.v:ℝ)*n < (w:ℝ))
    (hh : 12*w+24≤8*(d:ℤ)) :
    (w,s) ∈ indexFrontFirst n d i := by
  obtain ⟨he,hs⟩ := indexLast_grid_family hw hl hh
  exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
    (Or.inl (mem_indexLabels.mpr ⟨.fifth,w/2,s,hs,by simp [IndexFamily.signs],by
      rw [hi,he,IndexFamily.chargeCell,ite_eq_left]
      simp only [IndexFamily.right]
      omega,by rw [he]⟩))))))

private theorem indexLast_count_of_assign {n : ℕ} {α : Type*} [DecidableEq α]
    (T : Finset α) (f : α → Cell × IndexLabel) (L : IndexCellNumber n → Finset IndexLabel)
    (hinj : Function.Injective f) (hCell : ∀ x ∈ T, (f x).1 ∈ cells n)
    (hL : ∀ x ∈ T, ∀ i, (f x).1=indexCells n i → (f x).2 ∈ L i) :
    T.card ≤ ∑ i, (L i).card := by
  classical
  let S := T.image f
  have hs : (S : Set (Cell × IndexLabel)).MapsTo Prod.fst (cells n : Set Cell) := by
    intro a ha
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp ha
    exact hCell t ht
  have hcard : S.card = T.card := Finset.card_image_of_injective _ hinj
  have hFib := Finset.card_eq_sum_card_fiberwise (s:=S) (t:=cells n) hs
  rw [← Finset.sum_attach] at hFib
  have hIndex : (∑ i : IndexCellNumber n, (S.filter (fun x => x.1 = indexCells n i)).card) =
      ∑ b ∈ (cells n).attach, (S.filter (fun x => x.1 = b.val)).card :=
    Fintype.sum_equiv (indexOrder n) _ _ (fun _ => rfl)
  rw [← hcard,hFib,← hIndex]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.card_le_card_of_injOn Prod.snd _
  · intro a ha b hb h
    exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) h
  · intro a ha
    obtain ⟨ha,hEq⟩ := Finset.mem_filter.mp ha
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp ha
    exact hL t ht i hEq

private theorem indexLast_raw_lower (a b x C : ℝ) (hC : 0≤C)
    (hWidth : (1/2:ℝ)*x-C+1 ≤ b-a) :
    (1/2:ℝ)*max 0 x-C ≤ ((Finset.Icc ⌈a⌉ ⌊b⌋).card:ℝ) := by
  have h₁ := Int.ceil_lt_add_one a
  have h₂ := Int.sub_one_lt_floor b
  have h₃ : (⌊b⌋+1-⌈a⌉:ℤ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℤ) := by omega
  have h₄ : (⌊b⌋:ℝ)+1-(⌈a⌉:ℝ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℝ) := by exact_mod_cast h₃
  rw [Int.card_Icc]
  rcases le_or_gt x 0 with h|h
  · rw [max_eq_left h]
    exact le_trans (by linarith only [hC] : (1/2:ℝ)*0-C ≤ 0) (Nat.cast_nonneg _)
  · rw [max_eq_right h.le]
    linarith only [h₁,h₂,h₄,hWidth]

def indexLastSecondHi (d : ℕ) : ℝ := (8:ℝ)*d/12-2
def indexLastSecondSlots (n d : ℕ) : Finset ℤ :=
  Finset.Icc ⌈indexEndWideLo n d/4⌉ ⌊indexLastSecondHi d/4⌋

private theorem indexLast_second_slot {n d : ℕ} {t : ℤ} (ht : t ∈ indexLastSecondSlots n d) :
    (2:ℝ)*d-2*(Numeric.v:ℝ)*n < 4*(t:ℝ) ∧ 12*(4*t)+24≤8*(d:ℤ) := by
  rw [indexLastSecondSlots,Finset.mem_Icc,Int.ceil_le,Int.le_floor] at ht
  have h₁ := ht.1
  have h₂ := ht.2
  unfold indexEndWideLo at h₁
  unfold indexLastSecondHi at h₂
  refine ⟨by linarith only [h₁],?_⟩
  exact_mod_cast (show 12*(4*(t:ℝ))+24≤8*(d:ℝ) by linarith only [h₂])

theorem indexLastSecondLabelCount_ge (n d : ℕ) (hd : 0 < d) :
    (indexLastSecondSlots n d).card ≤ ∑ i, (indexLastSecondLabels n d i).card := by
  classical
  let f (t : ℤ) : Cell × IndexLabel := (IndexFamily.fifth.negCell d (4*t),(4*t,true))
  apply indexLast_count_of_assign (indexLastSecondSlots n d) f (indexLastSecondLabels n d)
  · intro t u htu
    have hh := congrArg (fun x : Cell × IndexLabel => x.2.1) htu
    change 4*t=4*u at hh
    omega
  · intro t ht
    obtain ⟨hl,hh⟩ := indexLast_second_slot ht
    change IndexFamily.fifth.negCell d (4*t) ∈ cells n
    exact indexLast_grid_cell hd (by omega) (by exact_mod_cast hl) hh
  · intro t ht i hi
    obtain ⟨hl,hh⟩ := indexLast_second_slot ht
    change IndexFamily.fifth.negCell d (4*t) = indexCells n i at hi
    change (4*t,true) ∈ indexLastSecondLabels n d i
    apply Finset.mem_filter.mpr
    exact ⟨indexLast_grid_first hi.symm (by omega) (by exact_mod_cast hl) hh,
      ⟨hi.symm,by exact_mod_cast hl⟩,by omega,rfl,hh⟩

theorem indexLastSecondCount_lower (n d : ℕ) (hd : 0 < d) :
    (1/2:ℝ)*rankRamp Numeric.v (3/2) n d-2 ≤
      ((∑ i,(indexLastSecondLabels n d i).card : ℕ):ℝ) := by
  have h : ((indexLastSecondSlots n d).card:ℝ) ≤ ((∑ i,(indexLastSecondLabels n d i).card : ℕ):ℝ) := by
    exact_mod_cast indexLastSecondLabelCount_ge n d hd
  apply le_trans _ h
  apply indexLast_raw_lower (indexEndWideLo n d/4) (indexLastSecondHi d/4)
    ((n:ℝ)*(Numeric.v:ℝ)-(d:ℝ)/(3/2)) 2 (by norm_num)
  unfold indexEndWideLo indexLastSecondHi
  linarith

def indexLastDeepHi (d : ℕ) : ℝ := (3:ℝ)*d/12-4
def indexLastDeepRaw (n d : ℕ) : Finset ℤ := Finset.Icc ⌈indexEndWideLo n d/4⌉ ⌊indexLastDeepHi d/4⌋
def indexLastDeepSlots (n d : ℕ) : Finset ℤ := (indexLastDeepRaw n d).erase 0

def indexLastPhasePoint (good : Bool) (d : ℕ) (t : ℤ) (s : Bool) : IndexLabel :=
  let off := if d%2=0 ∨ s=true then 2 else 0
  (4*t+(if good then off else 2-off),s)

private theorem indexLast_phasePoint_label (good : Bool) (d : ℕ) (t : ℤ) (s : Bool) :
    (indexLastPhasePoint good d t s).1=4*t ∨ (indexLastPhasePoint good d t s).1=4*t+2 := by
  unfold indexLastPhasePoint
  by_cases h : d%2=0 ∨ s=true <;> cases good <;> simp [h]

theorem indexLast_phasePoint_phase (good : Bool) (d : ℕ) (t : ℤ) (s : Bool) :
    indexTailEightPhase d (indexLastPhasePoint good d t s).1 s ↔ good=true := by
  by_cases h : d%2=0
  · cases good <;> cases s <;> simp [indexLastPhasePoint,indexTailEightPhase,h]
  · have h' : d%2=1 := by omega
    cases good <;> cases s <;> simp [indexLastPhasePoint,indexTailEightPhase,h']

private theorem indexLast_phase_slot {n d : ℕ} {t : ℤ} (ht : t ∈ indexLastDeepSlots n d)
    (good s : Bool) :
    let w := (indexLastPhasePoint good d t s).1
    (2:ℝ)*d-2*(Numeric.v:ℝ)*n < (w:ℝ) ∧ w%2=0 ∧ (w≤-2 ∨ 2≤w) ∧
      12*w+24≤3*(d:ℤ) := by
  dsimp only
  obtain ⟨h0,hr⟩ := Finset.mem_erase.mp ht
  rw [indexLastDeepRaw,Finset.mem_Icc,Int.ceil_le,Int.le_floor] at hr
  have h₁ := hr.1
  have h₂ := hr.2
  unfold indexEndWideLo at h₁
  unfold indexLastDeepHi at h₂
  let w := (indexLastPhasePoint good d t s).1
  have hw : w=4*t ∨ w=4*t+2 := indexLast_phasePoint_label good d t s
  change (2:ℝ)*d-2*(Numeric.v:ℝ)*n < (w:ℝ) ∧ w%2=0 ∧ (w≤-2 ∨ 2≤w) ∧ 12*w+24≤3*(d:ℤ)
  refine ⟨?_,by omega,by omega,?_⟩
  · rcases hw with hw|hw <;> rw [hw] <;> push_cast <;> linarith only [h₁]
  · exact_mod_cast (show 12*(w:ℝ)+24≤3*(d:ℝ) by
      rcases hw with hw|hw <;> rw [hw] <;> push_cast <;> linarith only [h₂])

def indexLastPhaseLabels (good : Bool) (n d : ℕ) (i : IndexCellNumber n) : Finset IndexLabel :=
  if good then indexLastFourthLabels n d i else indexLastThirdLabels n d i

theorem indexLastPhaseLabelCount_ge (good : Bool) (n d : ℕ) (hd : 0 < d) :
    2*(indexLastDeepSlots n d).card ≤ ∑ i, (indexLastPhaseLabels good n d i).card := by
  classical
  let T := (indexLastDeepSlots n d).product (Finset.univ : Finset Bool)
  let f (a : ℤ × Bool) : Cell × IndexLabel :=
    (IndexFamily.fifth.negCell d (indexLastPhasePoint good d a.1 a.2).1,indexLastPhasePoint good d a.1 a.2)
  have hT : T.card = 2*(indexLastDeepSlots n d).card := by
    simp [T,Finset.card_product,Nat.mul_comm]
  rw [← hT]
  apply indexLast_count_of_assign T f (indexLastPhaseLabels good n d)
  · rintro ⟨t,s⟩ ⟨u,v⟩ he
    have hs : s=v := congrArg (fun a : Cell × IndexLabel => a.2.2) he
    subst v
    have hw := congrArg (fun a : Cell × IndexLabel => a.2.1) he
    dsimp [f,indexLastPhasePoint] at hw
    exact Prod.ext (by omega) rfl
  · rintro ⟨t,s⟩ ht
    obtain ⟨hl,hw,_,hh⟩ := indexLast_phase_slot (Finset.mem_product.mp ht).1 good s
    change IndexFamily.fifth.negCell d (indexLastPhasePoint good d t s).1 ∈ cells n
    have htop : 12*(indexLastPhasePoint good d t s).1+24≤8*(d:ℤ) := by
      change 12*(indexLastPhasePoint good d t s).1+24≤3*(d:ℤ) at hh
      omega
    exact indexLast_grid_cell hd hw hl htop
  · rintro ⟨t,s⟩ ht i hi
    obtain ⟨hl,hw,hAbs,hh⟩ := indexLast_phase_slot (Finset.mem_product.mp ht).1 good s
    let w := (indexLastPhasePoint good d t s).1
    change IndexFamily.fifth.negCell d w = indexCells n i at hi
    change (w,s) ∈ indexLastPhaseLabels good n d i
    have htop : 12*w+24≤8*(d:ℤ) := by
      change 12*w+24≤3*(d:ℤ) at hh
      omega
    have ha : (w,s) ∈ indexFrontFirst n d i := indexLast_grid_first hi.symm hw hl htop
    have hW : indexLastDeepWindow n d i (w,s) := ⟨⟨hi.symm,hl⟩,hw,hAbs,hh⟩
    have hPhase : indexTailEightPhase d w s ↔ good=true := indexLast_phasePoint_phase good d t s
    cases good
    · exact indexLastThirdLabels_mem ha hW (fun h => Bool.false_ne_true (hPhase.mp h))
    · exact indexLastFourthLabels_mem ha hW (hPhase.mpr rfl)

private theorem indexLast_deep_slots_lower (n d : ℕ) :
    (1/2:ℝ)*rankRamp Numeric.v (8/7) n d-7/2 ≤ (indexLastDeepSlots n d).card := by
  have hR : (1/2:ℝ)*rankRamp Numeric.v (8/7) n d-5/2 ≤ (indexLastDeepRaw n d).card := by
    apply indexLast_raw_lower (indexEndWideLo n d/4) (indexLastDeepHi d/4)
      ((n:ℝ)*(Numeric.v:ℝ)-(d:ℝ)/(8/7)) (5/2) (by norm_num)
    unfold indexEndWideLo indexLastDeepHi
    linarith
  have hx : (indexLastDeepRaw n d).card ≤ (indexLastDeepSlots n d).card+1 := by
    unfold indexLastDeepSlots
    by_cases hz : 0 ∈ indexLastDeepRaw n d
    · exact (Finset.card_erase_add_one hz).symm.le
    · rw [Finset.erase_eq_of_notMem hz]
      omega
  have hx' : ((indexLastDeepRaw n d).card:ℝ) ≤ (indexLastDeepSlots n d).card+1 := by exact_mod_cast hx
  linarith only [hR,hx']

theorem indexLastPhaseCount_lower (good : Bool) (n d : ℕ) (hd : 0 < d) :
    rankRamp Numeric.v (8/7) n d-7 ≤ ((∑ i,(indexLastPhaseLabels good n d i).card : ℕ):ℝ) := by
  have h : 2*((indexLastDeepSlots n d).card:ℝ) ≤ ((∑ i,(indexLastPhaseLabels good n d i).card : ℕ):ℝ) := by
    exact_mod_cast indexLastPhaseLabelCount_ge good n d hd
  linarith only [h,indexLast_deep_slots_lower n d]

theorem indexLastThirdCount_lower (n d : ℕ) (hd : 0 < d) :
    rankRamp Numeric.v (8/7) n d-7 ≤ ((∑ i,(indexLastThirdLabels n d i).card : ℕ):ℝ) :=
  indexLastPhaseCount_lower false n d hd

theorem indexLastFourthCount_lower (n d : ℕ) (hd : 0 < d) :
    rankRamp Numeric.v (8/7) n d-7 ≤ ((∑ i,(indexLastFourthLabels n d i).card : ℕ):ℝ) :=
  indexLastPhaseCount_lower true n d hd

theorem indexLastCount_lower (n d : ℕ) (hd : 0 < d) :
    (1/2:ℝ)*rankRamp Numeric.v (3/2) n d+2*rankRamp Numeric.v (8/7) n d-16 ≤
      ((∑ i,(indexLastSecondLabels n d i).card : ℕ):ℝ) +
      ((∑ i,(indexLastThirdLabels n d i).card : ℕ):ℝ) +
      ((∑ i,(indexLastFourthLabels n d i).card : ℕ):ℝ) := by
  linarith only [indexLastSecondCount_lower n d hd,indexLastThirdCount_lower n d hd,indexLastFourthCount_lower n d hd]


end FibFrame.Gates
