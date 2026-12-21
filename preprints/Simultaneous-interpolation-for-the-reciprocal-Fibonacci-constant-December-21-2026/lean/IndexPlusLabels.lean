module

public import IndexPlusCharge

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open FibonacciMass FibonacciSpacing
open scoped BigOperators
namespace FibFrame.Gates

def indexPlusSlots (upper : Bool) (n d : ℕ) : Finset ℤ :=
  Finset.Icc ⌈(indexPlusWindowLo upper n d-1)/2⌉ ⌊(indexPlusWindowHi upper n d-1)/2⌋

def indexPlusLabel (t : ℤ) : ℤ := 2*t+1

theorem indexPlusLabel_inj : Function.Injective indexPlusLabel := by
  intro a b h
  unfold indexPlusLabel at h
  omega

theorem indexPlusLabel_odd (t : ℤ) : indexPlusLabel t % 2 = 1 := by
  unfold indexPlusLabel
  omega

theorem mem_indexPlusSlots {upper : Bool} {n d : ℕ} {t : ℤ} :
    t ∈ indexPlusSlots upper n d ↔
      indexPlusWindowLo upper n d ≤ (indexPlusLabel t:ℝ) ∧
      (indexPlusLabel t:ℝ) ≤ indexPlusWindowHi upper n d := by
  unfold indexPlusSlots indexPlusLabel
  rw [Finset.mem_Icc,Int.ceil_le,Int.le_floor]
  push_cast
  constructor
  · intro ⟨h₁,h₂⟩
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
  · intro ⟨h₁,h₂⟩
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩

private theorem indexPlusLeft_bounds (upper : Bool) : 4 ≤ indexPlusLeft upper ∧ indexPlusLeft upper ≤ 24 := by
  cases upper <;> decide

private theorem indexPlus_label_near {d : ℕ} (hd : 0 < d) {w v a b : ℤ}
    (ha : 4 ≤ a ∧ a ≤ 24) (hb : 4 ≤ b ∧ b ≤ 24)
    (he : 12*(w-v) = (a-b)*d) : -(2*(d:ℤ)) < w-v ∧ w-v < 2*d := by
  have hL := mul_le_mul_of_nonneg_right (show -20 ≤ a-b by omega) (show 0 ≤ (d:ℤ) by omega)
  have hU := mul_le_mul_of_nonneg_right (show a-b ≤ 20 by omega) (show 0 ≤ (d:ℤ) by omega)
  omega

theorem indexPlusCell_near (upper upper' : Bool) {d : ℕ} (hd : 0 < d)
    (w v : ℤ) (h₁ : indexPlusLeft upper*d < 12*w) (h₂ : indexPlusLeft upper'*d < 12*v)
    (he : indexPlusCell upper d w = indexPlusCell upper' d v) :
    -(2*(d:ℤ)) < w-v ∧ w-v < 2*d ∧ (w=v → upper=upper') := by
  have hh := congrArg indexSpan he
  rw [indexPlusCell_span upper d w h₁,indexPlusCell_span upper' d v h₂] at hh
  have hRel : 12*(w-v) = (indexPlusLeft upper-indexPlusLeft upper')*d := by linear_combination hh
  have hnear := indexPlus_label_near hd (indexPlusLeft_bounds upper) (indexPlusLeft_bounds upper') hRel
  refine ⟨hnear.1,hnear.2,?_⟩
  intro hW
  rw [hW,sub_self,mul_zero,eq_comm,mul_eq_zero] at hRel
  have hL := sub_eq_zero.mp (hRel.resolve_right (by exact_mod_cast hd.ne'))
  cases upper <;> cases upper' <;> norm_num [indexPlusLeft,indexPlusLeftLayer] at hL <;> rfl

theorem indexPlusCell_old_distinct (upper : Bool) (f : IndexFamily) {d : ℕ} (hd : 0 < d)
    (w v : ℤ) (h₁ : indexPlusLeft upper*d < 12*w)
    (he : indexPlusCell upper d w = f.chargeCell d v) :
    ¬ (2*(d:ℤ)) ∣ w-v := by
  have hsign : (f.chargeCell d v).1.positive = true := by rw [← he]; rfl
  have hnot : ¬12*v < f.right*d := by
    intro hv
    have hh := f.negCell_sign d v
    simp [IndexFamily.chargeCell,hv,hh] at hsign
  have h₀ := f.left_lt_right d hd
  have h₂ : f.left*d < 12*v := by omega
  have hh := congrArg indexSpan he
  simp only [IndexFamily.chargeCell,hnot,ite_false,indexPlusCell_span upper d w h₁,
    indexSpan_posCell f d v h₂] at hh
  have hRel : 12*(w-v) = (indexPlusLeft upper-f.left)*d := by linear_combination hh
  have hnear := indexPlus_label_near hd (indexPlusLeft_bounds upper) f.coeff_bound.1 hRel
  have hne : w ≠ v := by
    intro hW
    rw [hW,sub_self,mul_zero,eq_comm,mul_eq_zero] at hRel
    have hL := sub_eq_zero.mp (hRel.resolve_right (by exact_mod_cast hd.ne'))
    cases upper <;> cases f <;> norm_num [indexPlusLeft,indexPlusLeftLayer,IndexFamily.left] at hL
  by_cases hlt : w < v
  · apply indexNoRankBetween d (-1) _ (by omega) <;> omega
  · apply indexNoRankBetween d 0 _ (by omega) <;> omega

abbrev IndexPlusPick := Σ _ : Bool, ℤ × Bool

def indexPlusPicks (n d : ℕ) : Finset IndexPlusPick :=
  Finset.univ.sigma (fun upper : Bool => (indexPlusSlots upper n d).product Finset.univ)

def indexPlusAssigned (d : ℕ) (a : IndexPlusPick) : Cell × IndexLabel :=
  (indexPlusCell a.1 d (indexPlusLabel a.2.1),(indexPlusLabel a.2.1,a.2.2))

def indexPlusAssignedPicks (n d : ℕ) : Finset (Cell × IndexLabel) :=
  (indexPlusPicks n d).image (indexPlusAssigned d)

def indexPlusLabels (n d : ℕ) (i : IndexCellNumber n) : Finset IndexLabel :=
  ((indexPlusAssignedPicks n d).filter (fun a => a.1 = indexCells n i)).image Prod.snd

theorem mem_indexPlusPicks {n d : ℕ} {a : IndexPlusPick} :
    a ∈ indexPlusPicks n d ↔ a.2.1 ∈ indexPlusSlots a.1 n d := by
  rcases a with ⟨upper,t,s⟩
  simp only [indexPlusPicks,Finset.mem_sigma,Finset.mem_univ,true_and]
  exact Finset.mem_product.trans (by simp)

theorem mem_indexPlusLabels {n d : ℕ} {i : IndexCellNumber n} {a : IndexLabel} :
    a ∈ indexPlusLabels n d i ↔ ∃ upper : Bool, ∃ t s,
      t ∈ indexPlusSlots upper n d ∧ indexCells n i = indexPlusCell upper d (indexPlusLabel t) ∧
        a = (indexPlusLabel t,s) := by
  unfold indexPlusLabels indexPlusAssignedPicks
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hy,hc⟩ := Finset.mem_filter.mp hy
    obtain ⟨⟨upper,t,s⟩,ha,rfl⟩ := Finset.mem_image.mp hy
    have ht : t ∈ indexPlusSlots upper n d := (mem_indexPlusPicks (n:=n) (d:=d) (a:=⟨upper,(t,s)⟩)).mp ha
    exact ⟨upper,t,s,ht,hc.symm,rfl⟩
  · rintro ⟨upper,t,s,ht,hi,rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨indexPlusAssigned d ⟨upper,t,s⟩,Finset.mem_filter.mpr ⟨?_,hi.symm⟩,rfl⟩
    exact Finset.mem_image.mpr ⟨⟨upper,t,s⟩,(mem_indexPlusPicks (n:=n) (d:=d) (a:=⟨upper,(t,s)⟩)).mpr ht,rfl⟩

private theorem indexPlus_left_of_mem {n d : ℕ} (hd : 0 < d) {upper : Bool} {t : ℤ}
    (ht : t ∈ indexPlusSlots upper n d) : indexPlusLeft upper*d < 12*indexPlusLabel t := by
  have hR := indexPlusWindow_room upper n d (indexPlusLabel t) (mem_indexPlusSlots.mp ht).1
  have hLR := indexPlusLeft_lt_right upper d hd
  omega

theorem indexPlusAssigned_injOn (n d : ℕ) (hd : 0 < d) :
    Set.InjOn (indexPlusAssigned d) (indexPlusPicks n d : Set IndexPlusPick) := by
  rintro ⟨f,t,s⟩ ha ⟨g,u,v⟩ hb h
  have ht := (mem_indexPlusPicks (n:=n) (d:=d) (a:=⟨f,(t,s)⟩)).mp ha
  have hu := (mem_indexPlusPicks (n:=n) (d:=d) (a:=⟨g,(u,v)⟩)).mp hb
  have hC : indexPlusCell f d (indexPlusLabel t) = indexPlusCell g d (indexPlusLabel u) := congrArg Prod.fst h
  have hh : (indexPlusLabel t,s) = (indexPlusLabel u,v) := congrArg Prod.snd h
  have hL := congrArg Prod.fst hh
  have hS : s=v := congrArg Prod.snd hh
  have hf := (indexPlusCell_near f g hd _ _ (indexPlus_left_of_mem hd ht) (indexPlus_left_of_mem hd hu) hC).2.2 hL
  have htu := indexPlusLabel_inj hL
  subst g u v
  rfl

theorem indexPlusLabels_charged {p e d n : ℕ} (h : IndexRootParameters p e d) (hd : 400 < d)
    (i : IndexCellNumber n) (a : IndexLabel) (ha : a ∈ indexPlusLabels n d i) :
    IndexCharged (indexCells n) i p e d a := by
  obtain ⟨upper,t,s,ht,hi,rfl⟩ := mem_indexPlusLabels.mp ha
  exact indexPlus_charge upper h hd _ s (indexPlusLabel_odd t) (mem_indexPlusSlots.mp ht).1 i hi

theorem indexPlusLabels_separated {d n : ℕ} (hd : 0 < d) (i : IndexCellNumber n)
    (a b : IndexLabel) (ha : a ∈ indexPlusLabels n d i) (hb : b ∈ indexPlusLabels n d i)
    (hne : a ≠ b) : indexLabelSeparated d a b := by
  obtain ⟨f,t,s,ht,hi,rfl⟩ := mem_indexPlusLabels.mp ha
  obtain ⟨g,u,v,hu,hj,rfl⟩ := mem_indexPlusLabels.mp hb
  obtain ⟨hlo,hhi,_⟩ := indexPlusCell_near f g hd _ _ (indexPlus_left_of_mem hd ht) (indexPlus_left_of_mem hd hu)
    (hi.symm.trans hj)
  by_cases hh : indexPlusLabel t = indexPlusLabel u
  · exact Or.inr ⟨hh,fun hn => hne (Prod.ext hh hn)⟩
  · apply Or.inl
    by_cases ho : indexPlusLabel t < indexPlusLabel u
    · apply indexNoRankBetween d (-1) _ (by omega) <;> omega
    · apply indexNoRankBetween d 0 _ (by omega) <;> omega

theorem indexPlusLabels_old {d n : ℕ} (hd : 0 < d) (i : IndexCellNumber n)
    (a b : IndexLabel) (ha : a ∈ indexPlusLabels n d i) (hb : b ∈ indexLabels n d i) :
    ¬ (2*(d:ℤ)) ∣ a.1-b.1 := by
  obtain ⟨f,t,s,ht,hi,rfl⟩ := mem_indexPlusLabels.mp ha
  obtain ⟨g,u,v,hu,hv,hj,rfl⟩ := mem_indexLabels.mp hb
  exact indexPlusCell_old_distinct f g hd _ _ (indexPlus_left_of_mem hd ht) (hi.symm.trans hj)

theorem indexPlusLabels_disjoint {d n : ℕ} (hd : 0 < d) (i : IndexCellNumber n) :
    Disjoint (indexPlusLabels n d i) (indexLabels n d i) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  exact indexPlusLabels_old hd i a a ha hb (by rw [sub_self]; exact dvd_zero _)

theorem indexPlusLabelCount_eq (n d : ℕ) (hd : 0 < d) :
    (∑ i, (indexPlusLabels n d i).card) = ∑ upper : Bool, 2*(indexPlusSlots upper n d).card := by
  classical
  let S := indexPlusAssignedPicks n d
  have hs : (S : Set (Cell × IndexLabel)).MapsTo Prod.fst (cells n : Set Cell) := by
    intro a ha
    obtain ⟨⟨upper,t,s⟩,ht,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨h₁,h₂⟩ := mem_indexPlusSlots.mp ((mem_indexPlusPicks (n:=n) (d:=d) (a:=⟨upper,(t,s)⟩)).mp ht)
    exact indexPlusCell_mem upper n d _ hd h₁ h₂
  have hS := Finset.card_eq_sum_card_fiberwise (s:=S) (t:=cells n) hs
  rw [← Finset.sum_attach] at hS
  have hh (i : IndexCellNumber n) :
      (indexPlusLabels n d i).card = (S.filter (fun x => x.1 = indexCells n i)).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy
  simp_rw [hh]
  have hIndex : (∑ i : IndexCellNumber n, (S.filter (fun x => x.1 = indexCells n i)).card) =
      ∑ b ∈ (cells n).attach, (S.filter (fun x => x.1 = b.val)).card :=
    Fintype.sum_equiv (indexOrder n) _ _ (fun _ => rfl)
  rw [hIndex,← hS]
  unfold S indexPlusAssignedPicks
  rw [Finset.card_image_of_injOn (indexPlusAssigned_injOn n d hd),indexPlusPicks,Finset.card_sigma]
  apply Finset.sum_congr rfl
  intro upper _
  exact (Finset.card_product (indexPlusSlots upper n d) (Finset.univ : Finset Bool)).trans (by simp [Nat.mul_comm])

end FibFrame.Gates
