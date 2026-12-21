module

public import IndexPlusMiddleCount

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing
open scoped BigOperators
namespace FibFrame.Gates

def indexTailEightLo (n d : ℕ) : ℝ := indexPlusNegWindowLo n d+2
def indexTailEightHi (d : ℕ) : ℝ := (9:ℝ)*d/12-2

def indexTailEightGuard (d : ℕ) (w : ℤ) : Prop :=
  12*w+24 ≤ 8*(d:ℤ) ∨ 8*(d:ℤ)+24 ≤ 12*w

instance (d : ℕ) (w : ℤ) : Decidable (indexTailEightGuard d w) := by
  unfold indexTailEightGuard
  infer_instance

def indexTailEightSigns (d : ℕ) (odd : Bool) : Finset Bool :=
  if d%2=0 then (if odd then Finset.univ else ∅) else {odd}

def indexTailEightCountPhase (d : ℕ) (w : ℤ) (s : Bool) : Prop :=
  (d%2=0 ∧ w%4=2) ∨
    (d%2=1 ∧ ((w%4=0 ∧ s=false) ∨ (w%4=2 ∧ s=true)))

theorem indexTailEightSigns_subset (d : ℕ) (odd : Bool) :
    indexTailEightSigns d odd ⊆ indexPlusNegSigns odd := by
  cases odd <;> by_cases hd : d%2=0 <;> simp [indexTailEightSigns,indexPlusNegSigns,hd]

theorem indexTailEight_count_phase {d : ℕ} (odd : Bool) (t : ℤ) {s : Bool}
    (hs : s ∈ indexTailEightSigns d odd) :
    indexTailEightCountPhase d (indexPlusNegLabel odd t) s := by
  by_cases hd : d%2=0
  · left
    refine ⟨hd,?_⟩
    cases odd
    · simp [indexTailEightSigns,hd] at hs
    · change (4*t+2)%4=2
      omega
  · right
    refine ⟨by omega,?_⟩
    have hs' : s=odd := by simpa [indexTailEightSigns,hd] using hs
    subst s
    cases odd
    · exact Or.inl ⟨by change (4*t+0)%4=0; omega,rfl⟩
    · exact Or.inr ⟨by change (4*t+2)%4=2; omega,rfl⟩

def indexTailEightRawSlots (odd : Bool) (n d : ℕ) : Finset ℤ :=
  Finset.Icc ⌈(indexTailEightLo n d-indexPlusNegSlotPhase odd)/4⌉
    ⌊(indexTailEightHi d-indexPlusNegSlotPhase odd)/4⌋

def indexTailEightSlots (odd : Bool) (n d : ℕ) : Finset ℤ :=
  (indexTailEightRawSlots odd n d).filter (fun t => indexTailEightGuard d (indexPlusNegLabel odd t))

theorem mem_indexTailEightRawSlots {odd : Bool} {n d : ℕ} {t : ℤ} :
    t ∈ indexTailEightRawSlots odd n d ↔
      indexTailEightLo n d ≤ (indexPlusNegLabel odd t:ℝ) ∧
      (indexPlusNegLabel odd t:ℝ) ≤ indexTailEightHi d := by
  unfold indexTailEightRawSlots indexPlusNegLabel
  rw [Finset.mem_Icc,Int.ceil_le,Int.le_floor]
  push_cast
  constructor
  · intro ⟨h₁,h₂⟩
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
  · intro ⟨h₁,h₂⟩
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩

theorem indexTailEightSlots_subset (odd : Bool) (n d : ℕ) :
    indexTailEightSlots odd n d ⊆ indexPlusMiddleSlots odd n d := by
  intro t ht
  obtain ⟨h₁,h₂⟩ := mem_indexTailEightRawSlots.mp (Finset.mem_filter.mp ht).1
  have hD : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have hN : 0 ≤ (Mode.eightPos.cutoff:ℝ)*n :=
    mul_nonneg (cutoff_range _).1.le (Nat.cast_nonneg n)
  have hR : (indexPlusNegLabel odd t:ℝ) ≤ indexPlusMiddleWindowHi n d := by
    unfold indexTailEightHi at h₂
    unfold indexPlusMiddleWindowHi
    rw [le_sub_iff_add_le,min_def]
    split <;> linarith only [h₂,hD,hN]
  refine Finset.mem_filter.mpr ⟨mem_indexPlusMiddleRawSlots.mpr ⟨?_,hR⟩,?_⟩
  · unfold indexTailEightLo at h₁
    linarith only [h₁]
  · left
    have hb : 12*(indexPlusNegLabel odd t:ℝ)+24 ≤ 15*(d:ℝ) := by
      unfold indexTailEightHi at h₂
      linarith only [h₂,hD]
    exact_mod_cast hb

theorem indexTailEight_slot_cap {n d : ℕ} {w : ℤ}
    (hLo : indexTailEightLo n d ≤ (w:ℝ)) (hHi : (w:ℝ) ≤ indexTailEightHi d) :
    (w:ℝ) ≤ (8:ℝ)*d/12+2*(Mode.sixOther.cutoff:ℝ)*n := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hc : (Numeric.c:ℝ)/9 ≤ (Numeric.i:ℝ) := by norm_num [Numeric.c,Numeric.i]
  have hcn := mul_le_mul_of_nonneg_right hc hn
  unfold indexTailEightLo indexPlusNegWindowLo indexTailEightHi at *
  change (18:ℝ)*d/12-2*(Numeric.c:ℝ)*n+2 ≤ (w:ℝ) at hLo
  change (w:ℝ) ≤ (8:ℝ)*d/12+2*(Numeric.i:ℝ)*n
  linarith only [hLo,hHi,hcn]

def indexTailEightPicks (n d : ℕ) : Finset IndexPlusNegPick :=
  Finset.univ.sigma (fun odd : Bool => (indexTailEightSlots odd n d).product (indexTailEightSigns d odd))

def indexTailEightAssignedPicks (n d : ℕ) : Finset (Cell × IndexLabel) :=
  (indexTailEightPicks n d).image (indexPlusNegAssigned d)

def indexTailEightLabels (n d : ℕ) (i : IndexCellNumber n) : Finset IndexLabel :=
  ((indexTailEightAssignedPicks n d).filter (fun a => a.1 = indexCells n i)).image Prod.snd

theorem mem_indexTailEightPicks {n d : ℕ} {a : IndexPlusNegPick} :
    a ∈ indexTailEightPicks n d ↔ a.2.1 ∈ indexTailEightSlots a.1 n d ∧
      a.2.2 ∈ indexTailEightSigns d a.1 := by
  rcases a with ⟨odd,t,s⟩
  simp only [indexTailEightPicks,Finset.mem_sigma,Finset.mem_univ,true_and]
  exact Finset.mem_product

theorem mem_indexTailEightLabels {n d : ℕ} {i : IndexCellNumber n} {a : IndexLabel} :
    a ∈ indexTailEightLabels n d i ↔ ∃ odd : Bool, ∃ t s,
      t ∈ indexTailEightSlots odd n d ∧ s ∈ indexTailEightSigns d odd ∧
        indexCells n i = indexPlusNegCell d (indexPlusNegLabel odd t) ∧
        a = (indexPlusNegLabel odd t,s) := by
  unfold indexTailEightLabels indexTailEightAssignedPicks
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hy,hc⟩ := Finset.mem_filter.mp hy
    obtain ⟨⟨odd,t,s⟩,ha,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨ht,hs⟩ := (mem_indexTailEightPicks (n:=n) (d:=d) (a:=⟨odd,(t,s)⟩)).mp ha
    exact ⟨odd,t,s,ht,hs,hc.symm,rfl⟩
  · rintro ⟨odd,t,s,ht,hs,hi,rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨indexPlusNegAssigned d ⟨odd,t,s⟩,Finset.mem_filter.mpr ⟨?_,hi.symm⟩,rfl⟩
    exact Finset.mem_image.mpr
      ⟨⟨odd,t,s⟩,(mem_indexTailEightPicks (n:=n) (d:=d) (a:=⟨odd,(t,s)⟩)).mpr ⟨ht,hs⟩,rfl⟩

theorem indexTailEightLabels_subset (n d : ℕ) (i : IndexCellNumber n) :
    indexTailEightLabels n d i ⊆ indexMiddleLabels n d i := by
  intro a ha
  apply Finset.mem_union.mpr
  right
  obtain ⟨odd,t,s,ht,hs,hi,rfl⟩ := mem_indexTailEightLabels.mp ha
  exact mem_indexPlusMiddleLabels.mpr ⟨odd,t,s,indexTailEightSlots_subset odd n d ht,
    indexTailEightSigns_subset d odd hs,hi,rfl⟩

theorem indexTailEight_mem_conditions {n d : ℕ} {i : IndexCellNumber n} {w : ℤ} {s : Bool}
    (h : (w,s) ∈ indexTailEightLabels n d i) :
    indexTailEightCountPhase d w s ∧ 12*w+24 ≤ 9*(d:ℤ) ∧ indexTailEightGuard d w ∧
      (w:ℝ) ≤ (8:ℝ)*d/12+2*(Mode.sixOther.cutoff:ℝ)*n ∧ indexCells n i = indexPlusNegCell d w := by
  obtain ⟨odd,t,v,ht,hv,hi,he⟩ := mem_indexTailEightLabels.mp h
  cases he
  obtain ⟨hr,hG⟩ := Finset.mem_filter.mp ht
  obtain ⟨hLo,hHi⟩ := mem_indexTailEightRawSlots.mp hr
  have hW : 12*(indexPlusNegLabel odd t:ℝ)+24 ≤ 9*(d:ℝ) := by
    unfold indexTailEightHi at hHi
    linarith only [hHi]
  exact ⟨indexTailEight_count_phase odd t hv,by exact_mod_cast hW,hG,indexTailEight_slot_cap hLo hHi,hi⟩

theorem indexTailEightLabelCount_eq (n d : ℕ) (hd : 0 < d) :
    (∑ i, (indexTailEightLabels n d i).card) =
      ∑ odd : Bool, (indexTailEightSlots odd n d).card*(indexTailEightSigns d odd).card := by
  classical
  let S := indexTailEightAssignedPicks n d
  have hs : (S : Set (Cell × IndexLabel)).MapsTo Prod.fst (cells n : Set Cell) := by
    intro a ha
    obtain ⟨⟨odd,t,s⟩,ht,rfl⟩ := Finset.mem_image.mp ha
    have hh := ((mem_indexTailEightPicks (n:=n) (d:=d) (a:=⟨odd,(t,s)⟩)).mp ht).1
    have hM := indexTailEightSlots_subset odd n d hh
    obtain ⟨hl,hu⟩ := mem_indexPlusMiddleRawSlots.mp (Finset.mem_filter.mp hM).1
    exact indexPlusMiddleCell_mem n d _ hd hl hu
  have hS := Finset.card_eq_sum_card_fiberwise (s:=S) (t:=cells n) hs
  rw [← Finset.sum_attach] at hS
  have hh (i : IndexCellNumber n) :
      (indexTailEightLabels n d i).card = (S.filter (fun x => x.1 = indexCells n i)).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy
  simp_rw [hh]
  have hIndex : (∑ i : IndexCellNumber n, (S.filter (fun x => x.1 = indexCells n i)).card) =
      ∑ b ∈ (cells n).attach, (S.filter (fun x => x.1 = b.val)).card :=
    Fintype.sum_equiv (indexOrder n) _ _ (fun _ => rfl)
  rw [hIndex,← hS]
  unfold S indexTailEightAssignedPicks
  rw [Finset.card_image_of_injective _ (indexPlusNegAssigned_inj d),indexTailEightPicks,Finset.card_sigma]
  exact Finset.sum_congr rfl (fun odd _ => Finset.card_product (indexTailEightSlots odd n d) (indexTailEightSigns d odd))

end FibFrame.Gates
