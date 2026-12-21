module

public import IndexTailMerge

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing FibonacciMassCross
namespace FibFrame.Gates

def indexEndWideConditions (n d : ℕ) (i : IndexCellNumber n) (a : IndexLabel) : Prop :=
  indexCells n i = IndexFamily.fifth.negCell d a.1 ∧
    (a.1%4=2 ∨ a.1%4=0 ∧ a.2=false) ∧ 12*a.1+24 ≤ 16*(d:ℤ) ∧
    (12*a.1+24 ≤ 15*(d:ℤ) ∨ 15*(d:ℤ)+24 ≤ 12*a.1) ∧ (a.1:ℝ) ≤ IndexFamily.fourth.windowHi n d

def indexEndWideLabels (n d : ℕ) (i : IndexCellNumber n) : Finset IndexLabel := by
  classical
  exact (indexMiddleLabels n d i).filter (indexEndWideConditions n d i)

theorem indexEndWideLabels_subset (n d : ℕ) (i : IndexCellNumber n) :
    indexEndWideLabels n d i ⊆ indexMiddleLabels n d i := by
  classical
  exact Finset.filter_subset _ _

theorem indexEndWideLabels_conditions {n d : ℕ} {i : IndexCellNumber n} {w : ℤ} {s : Bool}
    (h : (w,s) ∈ indexEndWideLabels n d i) :
    indexCells n i = IndexFamily.fifth.negCell d w ∧ (w%4=2 ∨ w%4=0 ∧ s=false) ∧
      12*w+24 ≤ 16*(d:ℤ) ∧ (12*w+24 ≤ 15*(d:ℤ) ∨ 15*(d:ℤ)+24 ≤ 12*w) ∧
      (w:ℝ) ≤ IndexFamily.fourth.windowHi n d := by
  classical
  exact (Finset.mem_filter.mp h).2

def indexEndWideLo (n d : ℕ) : ℝ := (24:ℝ)*d/12-2*(Numeric.v:ℝ)*n+2
def indexEndWideHi (d : ℕ) : ℝ := (16:ℝ)*d/12-4
def indexEndWideRaw (n d : ℕ) := Finset.Icc ⌈indexEndWideLo n d/4⌉ ⌊indexEndWideHi d/4⌋
def indexEndWideGuard (d : ℕ) (t : ℤ) : Prop :=
  12*(4*t)+48 ≤ 15*(d:ℤ) ∨ 15*(d:ℤ)+24 ≤ 12*(4*t)
instance (d : ℕ) (t : ℤ) : Decidable (indexEndWideGuard d t) := by
  unfold indexEndWideGuard
  infer_instance
def indexEndWideSlots (n d : ℕ) := (indexEndWideRaw n d).filter (indexEndWideGuard d)
def indexEndWidePoint (t : ℤ) (k : Fin 3) : IndexLabel :=
  (4*t+(if k.val=0 then 0 else 2),decide (k.val=2))

private theorem indexEndWide_phase (t : ℤ) (k : Fin 3) :
    (indexEndWidePoint t k).1%4=2 ∨
      (indexEndWidePoint t k).1%4=0 ∧ (indexEndWidePoint t k).2=false := by
  by_cases h : k.val=0 <;> simp [indexEndWidePoint,h]

private theorem indexEndWide_geom {n d : ℕ} {t : ℤ} (ht : t ∈ indexEndWideSlots n d) (k : Fin 3) :
    ∃ u : ℤ, IndexFamily.fifth.label u = (indexEndWidePoint t k).1 ∧
      u ∈ IndexFamily.fifth.slots n d ∧ 12*(indexEndWidePoint t k).1+24 ≤ 16*(d:ℤ) ∧
      (12*(indexEndWidePoint t k).1+24 ≤ 15*(d:ℤ) ∨ 15*(d:ℤ)+24 ≤ 12*(indexEndWidePoint t k).1) ∧
      ((indexEndWidePoint t k).1:ℝ) ≤ IndexFamily.fourth.windowHi n d := by
  obtain ⟨ht,hg⟩ := Finset.mem_filter.mp ht
  unfold indexEndWideGuard at hg
  rw [indexEndWideRaw,Finset.mem_Icc,Int.ceil_le,Int.le_floor] at ht
  let w := (indexEndWidePoint t k).1
  have hw : w=4*t ∨ w=4*t+2 := by
    dsimp [w,indexEndWidePoint]
    split <;> omega
  have hl : (24:ℝ)*d/12-2*(Numeric.v:ℝ)*n+2 ≤ 4*(t:ℝ) := by
    unfold indexEndWideLo at ht
    linarith only [ht.1]
  have hr : 4*(t:ℝ) ≤ (16:ℝ)*d/12-4 := by
    unfold indexEndWideHi at ht
    linarith only [ht.2]
  have hhi : 12*w+24 ≤ 16*(d:ℤ) := by
    have h' : 12*(4*t)+48 ≤ 16*(d:ℤ) := by
      exact_mod_cast (show 12*(4*(t:ℝ))+48 ≤ 16*(d:ℝ) by linarith only [hr])
    omega
  have he : IndexFamily.fifth.label (w/2) = w := by
    simp [IndexFamily.label,IndexFamily.period,IndexFamily.phase]
    omega
  have hcap : (w:ℝ) ≤ IndexFamily.fourth.windowHi n d := by
    simp only [IndexFamily.windowHi,IndexFamily.left,IndexFamily.posMode,Mode.cutoff,Int.cast_ofNat]
    have hv : (Numeric.v:ℝ) ≤ 8*(Numeric.a:ℝ) := by norm_num [Numeric.v,Numeric.a]
    have hn := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α:=ℝ) n)
    rcases hw with hw|hw <;> rw [hw] <;> push_cast <;> linarith only [hl,hr,hn]
  refine ⟨w/2,he,IndexFamily.mem_slots.mpr ?_,hhi,by change 12*w+24 ≤ 15*(d:ℤ) ∨ 15*(d:ℤ)+24 ≤ 12*w; omega,hcap⟩
  rw [he]
  have ha : 0 ≤ (Numeric.a:ℝ) := by norm_num [Numeric.a]
  have han : 0 ≤ (2:ℝ)*(Numeric.a:ℝ)*n := mul_nonneg (mul_nonneg (by norm_num) ha) (by positivity)
  refine ⟨?_,?_,?_⟩
  · simp only [IndexFamily.windowLo,IndexFamily.right,IndexFamily.negMode,Mode.cutoff,Int.cast_ofNat]
    rcases hw with hw|hw <;> rw [hw] <;> push_cast <;> linarith only [hl]
  · simp only [IndexFamily.windowHi,IndexFamily.left,IndexFamily.posMode,Mode.cutoff,Int.cast_ofNat]
    rcases hw with hw|hw <;> rw [hw] <;> push_cast <;> linarith only [hr,han,Nat.cast_nonneg (α:=ℝ) d]
  · unfold IndexFamily.guard
    simp only [IndexFamily.left,IndexFamily.right]
    exact ⟨Or.inl (by omega),Or.inl (by omega)⟩

def indexEndWideAssign (d : ℕ) (a : ℤ × Fin 3) : Cell × IndexLabel :=
  (IndexFamily.fifth.negCell d (indexEndWidePoint a.1 a.2).1,indexEndWidePoint a.1 a.2)

theorem indexEndWideLabelCount_ge (n d : ℕ) (hd : 400 < d) :
    3*(indexEndWideSlots n d).card ≤ ∑ i, (indexEndWideLabels n d i).card := by
  classical
  let S := ((indexEndWideSlots n d).product (Finset.univ : Finset (Fin 3))).image (indexEndWideAssign d)
  have hS : (S : Set (Cell × IndexLabel)).MapsTo Prod.fst (cells n : Set Cell) := by
    intro a ha
    obtain ⟨⟨t,k⟩,hs,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨u,he,hu,hhi,hg,hcap⟩ := indexEndWide_geom (t:=t) (Finset.mem_product.mp hs).1 k
    have hc := indexChargeCell_mem IndexFamily.fifth (show 0<d by omega) hu
    rw [he,IndexFamily.chargeCell,ite_eq_left] at hc
    · exact hc
    · simp only [IndexFamily.right]
      omega
  have hinj : Function.Injective (indexEndWideAssign d) := by
    rintro ⟨t,k⟩ ⟨u,j⟩ he
    have h₁ := congrArg (fun z : Cell × IndexLabel => z.2.1) he
    have h₂ := congrArg (fun z : Cell × IndexLabel => z.2.2) he
    dsimp [indexEndWideAssign,indexEndWidePoint] at h₁ h₂
    have h₃ : k.val=2 ↔ j.val=2 := by simpa using h₂
    apply Prod.ext
    · change t=u
      split_ifs at h₁ <;> omega
    · apply Fin.ext
      change k.val=j.val
      split_ifs at h₁ <;> omega
  have hcard : S.card = 3*(indexEndWideSlots n d).card := by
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
    obtain ⟨u,he,hu,hhi,hg,hcap⟩ := indexEndWide_geom (t:=t) (Finset.mem_product.mp ht).1 s
    change IndexFamily.fifth.negCell d (indexEndWidePoint t s).1 = indexCells n i at hCell
    change indexEndWidePoint t s ∈ indexEndWideLabels n d i
    apply Finset.mem_filter.mpr
    refine ⟨?_,hCell.symm,indexEndWide_phase t s,hhi,hg,hcap⟩
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (mem_indexLabels.mpr
      ⟨.fifth,u,(indexEndWidePoint t s).2,hu,by simp [IndexFamily.signs],by
        rw [he,IndexFamily.chargeCell,ite_eq_left]
        · exact hCell.symm
        · simp only [IndexFamily.right]
          omega,by rw [he]⟩))))

theorem indexEndWide_slots_lower (n d : ℕ) :
    (1/2:ℝ)*rankRamp Numeric.v 3 n d - 6 ≤ (indexEndWideSlots n d).card := by
  let a := indexEndWideLo n d/4
  let b := indexEndWideHi d/4
  let x := (n:ℝ)*(Numeric.v:ℝ)-(d:ℝ)/3
  have h₁ := Int.ceil_lt_add_one a
  have h₂ := Int.sub_one_lt_floor b
  have h₃ : (⌊b⌋+1-⌈a⌉:ℤ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℤ) := by omega
  have h₄ : (⌊b⌋:ℝ)+1-(⌈a⌉:ℝ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℝ) := by exact_mod_cast h₃
  have hh : b-a = (1/2:ℝ)*x-3/2 := by unfold a b indexEndWideLo indexEndWideHi x; ring
  have hR : (1/2:ℝ)*max 0 x-3 ≤ (indexEndWideRaw n d).card := by
    change _ ≤ ((Finset.Icc ⌈a⌉ ⌊b⌋).card:ℝ)
    rw [Int.card_Icc]
    rcases le_or_gt x 0 with h|h
    · rw [max_eq_left h]
      exact le_trans (by norm_num : (1/2:ℝ)*0-3 ≤ 0) (Nat.cast_nonneg _)
    · rw [max_eq_right h.le]
      linarith only [h₁,h₂,h₄,hh]
  let T := (indexEndWideRaw n d).filter (fun t => ¬ indexEndWideGuard d t)
  have hT : (T.card:ℝ) ≤ 3 := by
    let q := (15*(d:ℤ))/48
    have sub : T ⊆ Finset.Icc (q-1) (q+1) := by
      intro t ht
      have hn := (Finset.mem_filter.mp ht).2
      unfold indexEndWideGuard at hn
      rw [Finset.mem_Icc]
      dsimp [q]
      omega
    have hs : T.card ≤ 3 := (Finset.card_le_card sub).trans (by rw [Int.card_Icc]; omega)
    exact_mod_cast hs
  have hs : (indexEndWideSlots n d).card + T.card = (indexEndWideRaw n d).card :=
    Finset.card_filter_add_card_filter_not (s:=indexEndWideRaw n d) _
  have hs' : ((indexEndWideSlots n d).card:ℝ)+T.card = (indexEndWideRaw n d).card := by exact_mod_cast hs
  change (1/2:ℝ)*max 0 x-6 ≤ _
  linarith only [hT,hR,hs']

theorem indexEndWideCount_lower (n d : ℕ) (hd : 400 < d) :
    (3/2:ℝ)*rankRamp Numeric.v 3 n d - 18 ≤ ((∑ i, (indexEndWideLabels n d i).card : ℕ):ℝ) := by
  have h : 3*((indexEndWideSlots n d).card:ℝ) ≤ ((∑ i,(indexEndWideLabels n d i).card : ℕ):ℝ) := by
    exact_mod_cast indexEndWideLabelCount_ge n d hd
  linarith only [h,indexEndWide_slots_lower n d]

end FibFrame.Gates
