module

public import IndexSharedPeriodCount

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing FibonacciMassCross
namespace FibFrame.Gates

def indexSharedSixNegativeLo (n d : ℕ) : ℝ := (d:ℝ)/3-(Numeric.e:ℝ)*n

def indexSharedSixNegativeSlots (n d : ℕ) : Finset ℤ :=
  Finset.Icc ⌈(2*indexSharedSixNegativeLo n d+2-indexSharedSixShift d)/4⌉
    ⌊((-2:ℝ)-indexSharedSixShift d)/4⌋

def indexSharedSixNegativeAssign (d : ℕ) (t : ℤ) : Cell × IndexLabel :=
  (indexSharedSixCell d (indexSharedSixLabel d t),(indexSharedSixLabel d t,false))

def indexSharedSixNegativeAssigned (n d : ℕ) := (indexSharedSixNegativeSlots n d).image (indexSharedSixNegativeAssign d)

def indexSharedSixNegativeLabels (n d : ℕ) (i : IndexCellNumber n) : Finset IndexLabel :=
  ((indexSharedSixNegativeAssigned n d).filter (fun a => a.1=indexCells n i)).image Prod.snd

theorem indexSharedSixNegative_point {n d : ℕ} {t : ℤ} (ht : t ∈ indexSharedSixNegativeSlots n d) :
    let w := indexSharedSixLabel d t
    w%2=0 ∧ (w/2-(d:ℤ))%2=0 ∧ w ≤ -2 ∧ indexSharedSixCell d w ∈ cells n := by
  dsimp only
  let w := indexSharedSixLabel d t
  have hW : (w:ℤ)=4*t+2*((d%2:ℕ):ℤ) := rfl
  have hLift : (w:ℝ)=4*(t:ℝ)+indexSharedSixShift d := by
    exact_mod_cast (show w=4*t+indexSharedSixShift d from rfl)
  have hEven : w%2=0 := by omega
  have hPhase : (w/2-(d:ℤ))%2=0 := by omega
  rw [indexSharedSixNegativeSlots,Finset.mem_Icc,Int.ceil_le,Int.le_floor] at ht
  have hLo : 2*indexSharedSixNegativeLo n d+2 ≤ (w:ℝ) := by linarith only [hLift,ht.1]
  have hHi : (w:ℝ) ≤ -2 := by linarith only [hLift,ht.2]
  have hWneg : w ≤ -2 := by exact_mod_cast hHi
  have hRem : (((2*(d:ℤ)-3*w).toNat:ℕ):ℤ)=2*(d:ℤ)-3*w := by omega
  have hRoom : (d:ℝ)/3-(Numeric.e:ℝ)*n = indexSharedSixNegativeLo n d := rfl
  refine ⟨hEven,hPhase,hWneg,mem_cells_real.mpr ⟨?_,?_⟩⟩
  · change 0 < (2*(d:ℤ)-3*w).toNat ∧ 4 ∣ (2*(d:ℤ)-3*w).toNat
    omega
  · change ((2*(d:ℤ)-3*w).toNat:ℝ) ≤ 6*(Numeric.e:ℝ)*n
    have hh : ((2*(d:ℤ)-3*w).toNat:ℝ)=2*(d:ℝ)-3*(w:ℝ) := by exact_mod_cast hRem
    linarith only [hh,hLo,hRoom]

theorem mem_indexSharedSixNegativeLabels {n d : ℕ} {i : IndexCellNumber n} {a : IndexLabel} :
    a ∈ indexSharedSixNegativeLabels n d i ↔ ∃ t ∈ indexSharedSixNegativeSlots n d,
      indexCells n i = indexSharedSixCell d (indexSharedSixLabel d t) ∧ a=(indexSharedSixLabel d t,false) := by
  constructor
  · intro ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hb,hi⟩ := Finset.mem_filter.mp hb
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hb
    exact ⟨t,ht,hi.symm,rfl⟩
  · rintro ⟨t,ht,hi,rfl⟩
    exact Finset.mem_image.mpr ⟨indexSharedSixNegativeAssign d t,
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨t,ht,rfl⟩,hi.symm⟩,rfl⟩

theorem indexSharedSixNegativeLabelCount_eq (n d : ℕ) :
    (∑ i, (indexSharedSixNegativeLabels n d i).card) = (indexSharedSixNegativeSlots n d).card := by
  classical
  let S := indexSharedSixNegativeAssigned n d
  have hS : (S : Set (Cell × IndexLabel)).MapsTo Prod.fst (cells n : Set Cell) := by
    intro a ha
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp ha
    exact (indexSharedSixNegative_point ht).2.2.2
  have hF := Finset.card_eq_sum_card_fiberwise (s:=S) (t:=cells n) hS
  rw [← Finset.sum_attach] at hF
  have hh (i : IndexCellNumber n) :
      (indexSharedSixNegativeLabels n d i).card = (S.filter (fun x => x.1 = indexCells n i)).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy
  simp_rw [hh]
  have hIndex : (∑ i : IndexCellNumber n, (S.filter (fun x => x.1 = indexCells n i)).card) =
      ∑ b ∈ (cells n).attach, (S.filter (fun x => x.1 = b.val)).card :=
    Fintype.sum_equiv (indexOrder n) _ _ (fun _ => rfl)
  rw [hIndex,← hF]
  change ((indexSharedSixNegativeSlots n d).image (indexSharedSixNegativeAssign d)).card = _
  apply Finset.card_image_of_injective
  intro s t hst
  have eq := congrArg (fun b : Cell × IndexLabel => b.2.1) hst
  change indexSharedSixLabel d s = indexSharedSixLabel d t at eq
  unfold indexSharedSixLabel at eq
  omega

theorem indexSharedSixNegativeCount_lower (n d : ℕ) :
    (1/2:ℝ)*rankRamp Numeric.e 3 n d-2 ≤
      ((∑ i, (indexSharedSixNegativeLabels n d i).card : ℕ):ℝ) := by
  rw [indexSharedSixNegativeLabelCount_eq]
  let a := (2*indexSharedSixNegativeLo n d+2-indexSharedSixShift d)/4
  let b : ℝ := (-2-indexSharedSixShift d)/4
  let x := (n:ℝ)*(Numeric.e:ℝ)-(d:ℝ)/3
  have h₁ := Int.ceil_lt_add_one a
  have h₂ := Int.sub_one_lt_floor b
  have h₃ : (⌊b⌋+1-⌈a⌉:ℤ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℤ) := by omega
  have h₄ : (⌊b⌋:ℝ)+1-(⌈a⌉:ℝ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℝ) := by exact_mod_cast h₃
  have hh : b-a = (1/2:ℝ)*x-1 := by unfold a b x indexSharedSixNegativeLo; ring
  change (1/2:ℝ)*max 0 x-2 ≤ ((Finset.Icc ⌈a⌉ ⌊b⌋).card:ℝ)
  rw [Int.card_Icc]
  rcases le_or_gt x 0 with h|h
  · rw [max_eq_left h]
    exact le_trans (by norm_num : (1/2:ℝ)*0-2 ≤ 0) (Nat.cast_nonneg _)
  · rw [max_eq_right h.le]
    linarith only [h₁,h₂,h₄,hh]


end FibFrame.Gates
