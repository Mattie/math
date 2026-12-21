module

public import IndexFiniteLabels
public import MassCross

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing
open scoped BigOperators
namespace FibFrame

theorem IndexFamily.rawSlots_lower (f : IndexFamily) (n d : ℕ) :
    max 0 ((f.windowHi n d-f.windowLo n d)/(f.period:ℝ))-1 ≤ (f.rawSlots n d).card := by
  let a := (f.windowLo n d-f.phase)/(f.period:ℝ)
  let b := (f.windowHi n d-f.phase)/(f.period:ℝ)
  have h₁ := Int.ceil_lt_add_one a
  have h₂ := Int.sub_one_lt_floor b
  have h₃ : (⌊b⌋+1-⌈a⌉:ℤ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℤ) := by omega
  have h₄ : (⌊b⌋:ℝ)+1-(⌈a⌉:ℝ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℝ) := by exact_mod_cast h₃
  have hh : (f.windowHi n d-f.windowLo n d)/(f.period:ℝ) = b-a := by
    unfold a b
    rw [← sub_div]
    ring
  rw [hh]
  change max 0 (b-a)-1 ≤ ((Finset.Icc ⌈a⌉ ⌊b⌋).card:ℝ)
  rw [Int.card_Icc]
  rcases le_or_gt (b-a) 0 with h|h
  · rw [max_eq_left h]
    exact le_trans (by norm_num : (0:ℝ)-1 ≤ 0) (Nat.cast_nonneg _)
  · rw [max_eq_right h.le]
    linarith

private theorem indexBad_card (f : IndexFamily) (S : Finset ℤ) (x : ℤ) :
    (S.filter (fun t => ¬(12*f.label t+24 ≤ x ∨ x+24 ≤ 12*f.label t))).card ≤ 5 := by
  let T := Finset.Icc (x/12-2) (x/12+2)
  have hT : T.card = 5 := by
    rw [show T = _ from rfl,Int.card_Icc]
    omega
  rw [← hT]
  apply Finset.card_le_card_of_injOn f.label _ (fun _ _ _ _ h => f.label_injective h)
  intro t ht
  have hc := (Finset.mem_filter.mp ht).2
  change f.label t ∈ T
  rw [show T = _ from rfl,Finset.mem_Icc]
  omega

theorem IndexFamily.slots_lower (f : IndexFamily) (n d : ℕ) :
    max 0 ((f.windowHi n d-f.windowLo n d)/(f.period:ℝ))-11 ≤ (f.slots n d).card := by
  let S := f.rawSlots n d
  let T := S.filter (fun t => ¬ f.guard d (f.label t))
  let U := S.filter (fun t => ¬(12*f.label t+24 ≤ f.left*d ∨ f.left*d+24 ≤ 12*f.label t))
  let V := S.filter (fun t => ¬(12*f.label t+24 ≤ f.right*d ∨ f.right*d+24 ≤ 12*f.label t))
  have hSub : T ⊆ U ∪ V := by
    intro t ht
    obtain ⟨ht,hg⟩ := Finset.mem_filter.mp ht
    change ¬ (_ ∧ _) at hg
    obtain h|h := not_and_or.mp hg
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨ht,h⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨ht,h⟩))
  have hU : U.card ≤ 5 := indexBad_card f S _
  have hV : V.card ≤ 5 := indexBad_card f S _
  have hT : T.card ≤ 10 := (Finset.card_le_card hSub).trans
    ((Finset.card_union_le U V).trans (Nat.add_le_add hU hV))
  have hs : (f.slots n d).card + T.card = S.card :=
    Finset.card_filter_add_card_filter_not (s:=S) _
  have hh := f.rawSlots_lower n d
  have hT' : (T.card:ℝ) ≤ 10 := by exact_mod_cast hT
  have hs' : ((f.slots n d).card:ℝ)+(T.card:ℝ) = (S.card:ℝ) := by exact_mod_cast hs
  change _ ≤ (S.card:ℝ) at hh
  linarith

namespace Gates
open FibonacciMassCross (A₁ A₂ A₃)

theorem indexLabelCount_lower (n d : ℕ) (hd : 0 < d) :
    6*max 0 ((n:ℝ)*A₁-(d:ℝ)/12) +
    (1/2)*max 0 ((n:ℝ)*A₂-(d:ℝ)/24) +
    2*max 0 ((n:ℝ)*A₃-(d:ℝ)/8) - 100 ≤ (indexLabelCount n d:ℝ) := by
  have h₁ (f : IndexFamily) (hf : f=.firstEven ∨ f=.firstOdd ∨ f=.third) :
      max 0 ((n:ℝ)*A₁-(d:ℝ)/12)-11 ≤ (f.slots n d).card := by
    have hh : (f.windowHi n d-f.windowLo n d)/(f.period:ℝ) = (n:ℝ)*A₁-(d:ℝ)/12 := by
      rcases hf with rfl|rfl|rfl <;>
        norm_num [IndexFamily.windowLo,IndexFamily.windowHi,IndexFamily.posMode,IndexFamily.negMode,
          IndexFamily.left,IndexFamily.right,IndexFamily.period,Mode.cutoff,A₁] <;> ring
    simpa only [hh] using f.slots_lower n d
  have h₂ : (1/2)*max 0 ((n:ℝ)*A₂-(d:ℝ)/24)-11 ≤ (IndexFamily.fourth.slots n d).card := by
    have hh : (IndexFamily.fourth.windowHi n d-IndexFamily.fourth.windowLo n d)/
        (IndexFamily.fourth.period:ℝ) = (1/2)*((n:ℝ)*A₂-(d:ℝ)/24) := by
      norm_num [IndexFamily.windowLo,IndexFamily.windowHi,IndexFamily.posMode,IndexFamily.negMode,
        IndexFamily.left,IndexFamily.right,IndexFamily.period,Mode.cutoff,A₂]; ring
    have he : max 0 ((1/2)*((n:ℝ)*A₂-(d:ℝ)/24)) =
        (1/2)*max 0 ((n:ℝ)*A₂-(d:ℝ)/24) := by
      rw [mul_max_of_nonneg _ _ (by norm_num : 0 ≤ (1/2:ℝ)),mul_zero]
    simpa only [hh,he] using IndexFamily.fourth.slots_lower n d
  have h₃ : max 0 ((n:ℝ)*A₃-(d:ℝ)/8)-11 ≤ (IndexFamily.fifth.slots n d).card := by
    have hh : (IndexFamily.fifth.windowHi n d-IndexFamily.fifth.windowLo n d)/
        (IndexFamily.fifth.period:ℝ) = (n:ℝ)*A₃-(d:ℝ)/8 := by
      norm_num [IndexFamily.windowLo,IndexFamily.windowHi,IndexFamily.posMode,IndexFamily.negMode,
        IndexFamily.left,IndexFamily.right,IndexFamily.period,Mode.cutoff,A₃]; ring
    simpa only [hh] using IndexFamily.fifth.slots_lower n d
  have hu : (Finset.univ : Finset IndexFamily) = {.firstEven,.firstOdd,.third,.fourth,.fifth} := rfl
  rw [indexLabelCount_eq n d hd]
  rw [hu]
  simp [Finset.sum_insert,IndexFamily.signs]
  linarith [h₁ .firstEven (Or.inl rfl),h₁ .firstOdd (Or.inr (Or.inl rfl)),h₁ .third (Or.inr (Or.inr rfl))]

end Gates
end FibFrame
