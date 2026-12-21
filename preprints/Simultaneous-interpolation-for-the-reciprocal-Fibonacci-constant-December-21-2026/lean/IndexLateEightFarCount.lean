module

public import IndexLateEightCount

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
open FibonacciMass FibonacciSpacing
open FibonacciMassCross (rankRamp)
open scoped BigOperators
namespace FibFrame.Gates

def indexLateEightFarHi (d : ℕ) : ℝ := (3:ℝ)*d/12-2

def indexLateEightFarRawSlots (odd : Bool) (n d : ℕ) : Finset ℤ :=
  Finset.Icc ⌈(indexTailEightLo n d-indexPlusNegSlotPhase odd)/4⌉
    ⌊(indexLateEightFarHi d-indexPlusNegSlotPhase odd)/4⌋

def indexLateEightFarSlots (odd : Bool) (n d : ℕ) : Finset ℤ :=
  (indexLateEightFarRawSlots odd n d).filter (fun t => indexPlusNegLabel odd t≠0)

theorem mem_indexLateEightFarRawSlots {odd : Bool} {n d : ℕ} {t : ℤ} :
    t ∈ indexLateEightFarRawSlots odd n d ↔
      indexTailEightLo n d ≤ (indexPlusNegLabel odd t:ℝ) ∧
        (indexPlusNegLabel odd t:ℝ) ≤ indexLateEightFarHi d := by
  unfold indexLateEightFarRawSlots indexPlusNegLabel
  rw [Finset.mem_Icc,Int.ceil_le,Int.le_floor]
  push_cast
  constructor
  · intro ⟨h₁,h₂⟩
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
  · intro ⟨h₁,h₂⟩
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩

theorem indexLateEightFar_record {odd : Bool} {n d : ℕ} {t : ℤ}
    (ht : t∈indexLateEightFarSlots odd n d) :
    let w := indexPlusNegLabel odd t
    w%2=0 ∧ (w≤-2 ∨ 2≤w) ∧ 12*w+24≤3*(d:ℤ) ∧ (w:ℝ)≤2*(Mode.onePos.cutoff:ℝ)*n := by
  dsimp only
  obtain ⟨hRaw,hn⟩ := Finset.mem_filter.mp ht
  obtain ⟨hLo,hHi⟩ := mem_indexLateEightFarRawSlots.mp hRaw
  have hw : indexPlusNegLabel odd t%2=0 := by cases odd <;> simp [indexPlusNegLabel,indexPlusNegSlotPhase] <;> omega
  have hW : 12*(indexPlusNegLabel odd t:ℝ)+24≤3*(d:ℝ) := by unfold indexLateEightFarHi at hHi; linarith only [hHi]
  have hc : (Numeric.c:ℝ)/5≤(Numeric.u:ℝ) := by norm_num [Numeric.c,Numeric.u]
  have hcn := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) n)
  refine ⟨hw,by omega,by exact_mod_cast hW,?_⟩
  unfold indexTailEightLo indexPlusNegWindowLo at hLo
  change (18:ℝ)*d/12-2*(Numeric.c:ℝ)*n+2≤(indexPlusNegLabel odd t:ℝ) at hLo
  change (indexPlusNegLabel odd t:ℝ)≤2*(Numeric.u:ℝ)*n
  linarith only [hLo,hW,hcn]

theorem indexLateEightFar_subset_slots (odd : Bool) (n d : ℕ) :
    indexLateEightFarSlots odd n d ⊆ indexTailEightSlots odd n d := by
  intro t ht
  obtain ⟨hRaw,_⟩ := Finset.mem_filter.mp ht
  obtain ⟨hLo,hHi⟩ := mem_indexLateEightFarRawSlots.mp hRaw
  have hB := (indexLateEightFar_record ht).2.2.1
  apply Finset.mem_filter.mpr
  constructor
  · apply mem_indexTailEightRawSlots.mpr
    refine ⟨hLo,?_⟩
    unfold indexLateEightFarHi at hHi
    unfold indexTailEightHi
    linarith only [hHi,Nat.cast_nonneg (α:=ℝ) d]
  · exact Or.inl (by omega)

theorem indexLateEightFar_slots_lower (odd : Bool) (n d : ℕ) :
    (1/2:ℝ)*rankRamp Numeric.c (8/5) n d-3≤(indexLateEightFarSlots odd n d).card := by
  let a := (indexTailEightLo n d-indexPlusNegSlotPhase odd)/4
  let b := (indexLateEightFarHi d-indexPlusNegSlotPhase odd)/4
  let x := (n:ℝ)*(Numeric.c:ℝ)-(d:ℝ)/(8/5)
  have h₁ := Int.ceil_lt_add_one a
  have h₂ := Int.sub_one_lt_floor b
  have h₃ : (⌊b⌋+1-⌈a⌉:ℤ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℤ) := by omega
  have h₄ : (⌊b⌋:ℝ)+1-(⌈a⌉:ℝ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℝ) := by exact_mod_cast h₃
  have hh : b-a=(1/2:ℝ)*x-1 := by
    unfold a b x indexTailEightLo indexLateEightFarHi indexPlusNegWindowLo Mode.cutoff
    ring
  have hR : (1/2:ℝ)*max 0 x-2 ≤ (indexLateEightFarRawSlots odd n d).card := by
    change _ ≤ ((Finset.Icc ⌈a⌉ ⌊b⌋).card:ℝ)
    rw [Int.card_Icc]
    rcases le_or_gt x 0 with h|h
    · rw [max_eq_left h]
      exact le_trans (by norm_num : (1/2:ℝ)*0-2 ≤ 0) (Nat.cast_nonneg _)
    · rw [max_eq_right h.le]
      linarith only [h₁,h₂,h₄,hh]
  let T := (indexLateEightFarRawSlots odd n d).filter (fun t => ¬ indexPlusNegLabel odd t≠0)
  have hT : (T.card:ℝ)≤1 := by
    exact_mod_cast (show T.card≤1 by
      apply Finset.card_le_one.mpr
      intro t ht u hu
      exact indexPlusNegLabel_inj odd ((not_not.mp (Finset.mem_filter.mp ht).2).trans
        (not_not.mp (Finset.mem_filter.mp hu).2).symm))
  have hs : (indexLateEightFarSlots odd n d).card + T.card = (indexLateEightFarRawSlots odd n d).card :=
    Finset.card_filter_add_card_filter_not (s:=indexLateEightFarRawSlots odd n d) _
  have hs' : ((indexLateEightFarSlots odd n d).card:ℝ)+T.card=(indexLateEightFarRawSlots odd n d).card := by
    exact_mod_cast hs
  change (1/2:ℝ)*max 0 x-3≤_
  linarith only [hT,hR,hs']

def indexLateEightFarPicks (signs : Bool → Finset Bool) (n d : ℕ) : Finset IndexPlusNegPick :=
  Finset.univ.sigma (fun odd : Bool => (indexLateEightFarSlots odd n d).product (signs odd))
def indexLateEightFarAssigned (signs : Bool → Finset Bool) (n d : ℕ) : Finset (Cell × IndexLabel) :=
  (indexLateEightFarPicks signs n d).image (indexPlusNegAssigned d)
def indexLateEightFarLabels (signs : Bool → Finset Bool) (n d : ℕ) (i : IndexCellNumber n) : Finset IndexLabel :=
  ((indexLateEightFarAssigned signs n d).filter (fun a => a.1=indexCells n i)).image Prod.snd

theorem mem_indexLateEightFarPicks {signs : Bool → Finset Bool} {n d : ℕ} {a : IndexPlusNegPick} :
    a ∈ indexLateEightFarPicks signs n d ↔
      a.2.1∈indexLateEightFarSlots a.1 n d ∧ a.2.2∈signs a.1 := by
  rcases a with ⟨odd,t,s⟩
  simp only [indexLateEightFarPicks,Finset.mem_sigma,Finset.mem_univ,true_and]
  exact Finset.mem_product

theorem mem_indexLateEightFarLabels {signs : Bool → Finset Bool} {n d : ℕ}
    {i : IndexCellNumber n} {a : IndexLabel} :
    a∈indexLateEightFarLabels signs n d i ↔ ∃ odd : Bool, ∃ t s,
      t∈indexLateEightFarSlots odd n d ∧ s∈signs odd ∧
        indexCells n i=indexPlusNegCell d (indexPlusNegLabel odd t) ∧ a=(indexPlusNegLabel odd t,s) := by
  unfold indexLateEightFarLabels indexLateEightFarAssigned
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hy,hc⟩ := Finset.mem_filter.mp hy
    obtain ⟨⟨odd,t,s⟩,ha,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨ht,hs⟩ := (mem_indexLateEightFarPicks (a:=⟨odd,(t,s)⟩)).mp ha
    exact ⟨odd,t,s,ht,hs,hc.symm,rfl⟩
  · rintro ⟨odd,t,s,ht,hs,hi,rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨indexPlusNegAssigned d ⟨odd,t,s⟩,Finset.mem_filter.mpr ⟨?_,hi.symm⟩,rfl⟩
    exact Finset.mem_image.mpr ⟨⟨odd,t,s⟩, (mem_indexLateEightFarPicks (a:=⟨odd,(t,s)⟩)).mpr ⟨ht,hs⟩,rfl⟩

theorem indexLateEightFar_count_eq (signs : Bool → Finset Bool) (n d : ℕ) (hd : 0 < d) :
    (∑ i, (indexLateEightFarLabels signs n d i).card)=
      ∑ odd : Bool, (indexLateEightFarSlots odd n d).card*(signs odd).card := by
  classical
  let S := indexLateEightFarAssigned signs n d
  have hs : (S : Set (Cell × IndexLabel)).MapsTo Prod.fst (cells n : Set Cell) := by
    intro a ha
    obtain ⟨⟨odd,t,s⟩,ht,rfl⟩ := Finset.mem_image.mp ha
    have hh := ((mem_indexLateEightFarPicks (a:=⟨odd,(t,s)⟩)).mp ht).1
    have hM := indexTailEightSlots_subset odd n d (indexLateEightFar_subset_slots odd n d hh)
    obtain ⟨hl,hu⟩ := mem_indexPlusMiddleRawSlots.mp (Finset.mem_filter.mp hM).1
    exact indexPlusMiddleCell_mem n d _ hd hl hu
  have hS := Finset.card_eq_sum_card_fiberwise (s:=S) (t:=cells n) hs
  rw [← Finset.sum_attach] at hS
  have hh (i : IndexCellNumber n) :
      (indexLateEightFarLabels signs n d i).card=(S.filter (fun x => x.1=indexCells n i)).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy
  simp_rw [hh]
  have hIndex : (∑ i : IndexCellNumber n, (S.filter (fun x => x.1=indexCells n i)).card)=
      ∑ b ∈ (cells n).attach, (S.filter (fun x => x.1=b.val)).card :=
    Fintype.sum_equiv (indexOrder n) _ _ (fun _ => rfl)
  rw [hIndex,← hS]
  unfold S indexLateEightFarAssigned
  rw [Finset.card_image_of_injective _ (indexPlusNegAssigned_inj d),indexLateEightFarPicks,Finset.card_sigma]
  exact Finset.sum_congr rfl (fun odd _ => Finset.card_product (indexLateEightFarSlots odd n d) (signs odd))

theorem indexLateEightFar_count_lower (signs : Bool → Finset Bool) (n d : ℕ) (hd : 0 < d) :
    ((∑ odd : Bool, (signs odd).card : ℕ):ℝ)*((1/2:ℝ)*rankRamp Numeric.c (8/5) n d-3) ≤
      ((∑ i, (indexLateEightFarLabels signs n d i).card : ℕ):ℝ) := by
  rw [indexLateEightFar_count_eq signs n d hd]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro odd _
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (indexLateEightFar_slots_lower odd n d) (Nat.cast_nonneg _)

end FibFrame.Gates
