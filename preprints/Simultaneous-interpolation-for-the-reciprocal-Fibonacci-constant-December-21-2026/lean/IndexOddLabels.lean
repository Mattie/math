module

public import IndexOddWindow

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing
open scoped BigOperators
namespace FibFrame.Gates

def oddConditions (upper : Bool) (n d : ℕ) (i : IndexCellNumber n) (w : ℤ) : Prop :=
  indexCells n i = (oddFamily upper).negCell d w ∧ w%2=1 ∧
    12*w+24 ≤ (oddBase upper+1)*d ∧ oddGuard upper d w ∧
    (w:ℝ) ≤ (oddBase upper:ℝ)*d/12+2*(Mode.sixPos.cutoff:ℝ)*n

def oddLabels (upper : Bool) (n d : ℕ) (i : IndexCellNumber n) : Finset IndexLabel := by
  classical
  exact (indexMiddleLabels n d i).filter (fun a => oddConditions upper n d i a.1)

theorem oddLabels_subset (upper : Bool) (n d : ℕ) (i : IndexCellNumber n) :
    oddLabels upper n d i ⊆ indexMiddleLabels n d i := by
  classical
  exact Finset.filter_subset _ _

theorem oddLabels_mem {upper : Bool} {n d : ℕ} {i : IndexCellNumber n} {a : IndexLabel}
    (ha : a ∈ oddLabels upper n d i) : oddConditions upper n d i a.1 := by
  classical
  exact (Finset.mem_filter.mp ha).2

theorem oddSlotMem {upper : Bool} {n d : ℕ} (hd : 400 < d) {t : ℤ} (ht : t ∈ oddSlots upper n d)
    (s : Bool) (i : IndexCellNumber n) (hi : indexCells n i = (oddFamily upper).negCell d (2*t+1)) :
    (2*t+1,s) ∈ oddLabels upper n d i := by
  classical
  obtain ⟨hs,he⟩ := oddSlotEarlier hd ht
  obtain ⟨hr,hcap⟩ := oddSlotRoom ht
  have hg := (oddSlotBounds ht).2.2
  have hw : (2*t+1)%2=1 := by omega
  apply Finset.mem_filter.mpr
  refine ⟨?_,hi,hw,hr,hg,hcap⟩
  exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (mem_indexLabels.mpr
    ⟨oddFamily upper,t,s,hs,by cases upper <;> simp [oddFamily,IndexFamily.signs],by
      rw [hi,oddLabel,IndexFamily.chargeCell,ite_eq_left (by omega)],by rw [oddLabel]⟩))))

def oddAssign (upper : Bool) (d : ℕ) (a : ℤ × Bool) : Cell × IndexLabel :=
  ((oddFamily upper).negCell d (2*a.1+1),(2*a.1+1,a.2))

theorem oddLabelCount_ge (upper : Bool) (n d : ℕ) (hd : 400 < d) :
    2*(oddSlots upper n d).card ≤ ∑ i, (oddLabels upper n d i).card := by
  classical
  let S := ((oddSlots upper n d).product (Finset.univ : Finset Bool)).image (oddAssign upper d)
  have hS : (S : Set (Cell × IndexLabel)).MapsTo Prod.fst (cells n : Set Cell) := by
    intro a ha
    obtain ⟨⟨t,s⟩,hs,rfl⟩ := Finset.mem_image.mp ha
    exact oddSlotCell hd (Finset.mem_product.mp hs).1
  have hinj : Function.Injective (oddAssign upper d) := by
    rintro ⟨t,s⟩ ⟨u,v⟩ he
    have h₁ := congrArg (fun z : Cell × IndexLabel => z.2.1) he
    have h₂ := congrArg (fun z : Cell × IndexLabel => z.2.2) he
    change 2*t+1=2*u+1 at h₁
    change s=v at h₂
    exact Prod.ext (by omega) h₂
  have hcard : S.card = 2*(oddSlots upper n d).card := by
    rw [show S = _ from rfl,Finset.card_image_of_injective _ hinj]
    calc
      _ = (oddSlots upper n d).card * (Finset.univ : Finset Bool).card := Finset.card_product _ _
      _ = _ := by simp [Nat.mul_comm]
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
    exact oddSlotMem hd (Finset.mem_product.mp ht).1 s i hCell.symm

end FibFrame.Gates
