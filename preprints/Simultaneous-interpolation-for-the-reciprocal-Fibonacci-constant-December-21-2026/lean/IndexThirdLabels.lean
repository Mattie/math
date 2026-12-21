module

public import IndexOddCount

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing FibonacciMassCross
namespace FibFrame.Gates

def thirdHi (upper : Bool) (d : ℕ) : ℝ := ((oddBase upper:ℝ)-12)*d/12 - 2

def thirdSlots (upper : Bool) (n d : ℕ) : Finset ℤ :=
  Finset.Icc ⌈(oddLo upper n d-1)/2⌉ ⌊(thirdHi upper d-1)/2⌋

def thirdLabels (upper : Bool) (n d : ℕ) (i : IndexCellNumber n) : Finset IndexLabel :=
  (oddLabels upper n d i).filter fun a => 12*a.1+24 ≤ (oddBase upper-12)*d

def indexThirdLabels (n d : ℕ) (i : IndexCellNumber n) : Finset IndexLabel :=
  thirdLabels false n d i ∪ thirdLabels true n d i

theorem indexThirdLabels_subset (n d : ℕ) (i : IndexCellNumber n) :
    indexThirdLabels n d i ⊆ indexThreeLabels n d i :=
  fun _ ha => Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
    ((Finset.mem_union.mp ha).imp (fun h => (Finset.mem_filter.mp h).1) (fun h => (Finset.mem_filter.mp h).1))))

variable {upper : Bool} {n d : ℕ} {t : ℤ}

theorem thirdSlotUpper (ht : t ∈ thirdSlots upper n d) :
    12*(2*t+1)+24 ≤ (oddBase upper-12)*(d:ℤ) := by
  have hh := Int.le_floor.mp (Finset.mem_Icc.mp ht).2
  unfold thirdHi at hh
  have h : 12*(2*(t:ℝ)+1)+24 ≤ ((oddBase upper:ℝ)-12)*d := by linarith
  exact_mod_cast h

theorem thirdSlotEarlier (hd : 400 < d) (ht : t ∈ thirdSlots upper n d) :
    t ∈ oddSlots upper n d := by
  have hh := thirdSlotUpper ht
  have hr : 12*(2*t+1)+24 ≤ oddBase upper*(d:ℤ) := by rw [sub_mul] at hh; omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1,?_⟩,Or.inl hr⟩
  rw [Int.le_floor]
  have hs : (t:ℝ) ≤ (thirdHi upper d-1)/2 := Int.le_floor.mp (Finset.mem_Icc.mp ht).2
  unfold thirdHi at hs
  unfold oddHi
  linarith [Nat.cast_nonneg (α:=ℝ) d]

theorem thirdSlotMem (hd : 400 < d) (ht : t ∈ thirdSlots upper n d)
    (s : Bool) (i : IndexCellNumber n) (hi : indexCells n i = (oddFamily upper).negCell d (2*t+1)) :
    (2*t+1,s) ∈ thirdLabels upper n d i :=
  Finset.mem_filter.mpr ⟨oddSlotMem hd (thirdSlotEarlier hd ht) s i hi,thirdSlotUpper ht⟩

def thirdAssign (upper : Bool) (d : ℕ) (a : ℤ × Bool) : Cell × IndexLabel :=
  ((oddFamily upper).negCell d (2*a.1+1),(2*a.1+1,a.2))

theorem thirdLabelCount_ge (upper : Bool) (n d : ℕ) (hd : 400 < d) :
    2*(thirdSlots upper n d).card ≤ ∑ i, (thirdLabels upper n d i).card := by
  classical
  let S := ((thirdSlots upper n d).product (Finset.univ : Finset Bool)).image (thirdAssign upper d)
  have hS : (S : Set (Cell × IndexLabel)).MapsTo Prod.fst (cells n : Set Cell) := by
    intro a ha
    obtain ⟨⟨t,s⟩,hs,rfl⟩ := Finset.mem_image.mp ha
    exact oddSlotCell hd (thirdSlotEarlier hd (Finset.mem_product.mp hs).1)
  have hinj : Function.Injective (thirdAssign upper d) := by
    rintro ⟨t,s⟩ ⟨u,v⟩ he
    have h₁ := congrArg (fun z : Cell × IndexLabel => z.2.1) he
    have h₂ := congrArg (fun z : Cell × IndexLabel => z.2.2) he
    change 2*t+1=2*u+1 at h₁
    change s=v at h₂
    exact Prod.ext (by omega) h₂
  have hcard : S.card = 2*(thirdSlots upper n d).card := by
    rw [show S = _ from rfl,Finset.card_image_of_injective _ hinj]
    calc
      _ = (thirdSlots upper n d).card * (Finset.univ : Finset Bool).card := Finset.card_product _ _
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
    exact thirdSlotMem hd (Finset.mem_product.mp ht).1 s i hCell.symm

end FibFrame.Gates
