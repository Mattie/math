module

public import LambertGap.OriginPathData
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! The cut count and the exponent bound for families of disjoint paths. -/

namespace LambertGap.Origin

open scoped BigOperators

variable {ι : Type*} [Fintype ι] {b : ℕ}

/-- The paths crossing a cut are the paths that have started, with those that
have already ended removed. The target permutation preserves the second count. -/
theorem cutDemand_eq_card_crosses (src dst : ι → ℕ) (f : PathFamily ι b) (k : ℕ)
    (hvalid : Valid src dst f) :
    cutDemand src dst k =
      (Finset.univ.filter fun i => src i < k ∧ k ≤ dst (f.1 i)).card := by
  classical
  let started := Finset.univ.filter fun i => src i < k
  let ended := Finset.univ.filter fun i => dst (f.1 i) < k
  have hsubset : ended ⊆ started := by
    intro i hi
    have hi' : dst (f.1 i) < k := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hvalid i).trans hi'⟩
  have hended : ended.card = (Finset.univ.filter fun i => dst i < k).card :=
    Finset.card_equiv f.1 (by simp [ended])
  have hcrosses : started \ ended =
      Finset.univ.filter fun i => src i < k ∧ k ≤ dst (f.1 i) := by
    ext i
    simp [started, ended, not_lt]
  change started.card - (Finset.univ.filter fun i => dst i < k).card = _
  rw [← hended, ← Finset.card_sdiff_of_subset hsubset, hcrosses]

/-- For distinct sources, at most `k` paths can have started before cut `k`. -/
theorem cutDemand_le_cut (src dst : ι → ℕ) (k : ℕ) (hsrc : Function.Injective src) :
    cutDemand src dst k ≤ k := by
  calc
    cutDemand src dst k ≤ (Finset.univ.filter fun i => src i < k).card := Nat.sub_le _ _
    _ ≤ (Finset.range k).card := Finset.card_le_card_of_injOn src
      (fun _ hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) hsrc.injOn
    _ = k := Finset.card_range k

/-- The demand at a cut is at most the number of targets at or above that cut. -/
theorem cutDemand_le_card_targets (src dst : ι → ℕ) (k : ℕ) :
    cutDemand src dst k ≤ (Finset.univ.filter fun i => k ≤ dst i).card := by
  have hsrc := Finset.card_filter_le (Finset.univ : Finset ι) (fun i => src i < k)
  have hdst := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => dst i < k)
  simp only [not_lt] at hdst
  unfold cutDemand
  omega

private theorem choose_card_two_le_sum (s : Finset ℕ) : s.card.choose 2 ≤ ∑ n ∈ s, n := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    have ha : a ∉ s := fun h => (lt_irrefl a) (hmax a h)
    have hcard : s.card ≤ a := by
      rw [← Finset.card_range a]
      exact Finset.card_le_card fun x hx => Finset.mem_range.mpr (hmax x hx)
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, Nat.choose_succ_succ,
      Nat.choose_one_right]
    exact Nat.add_le_add hcard ih

/-- At any cut, a disjoint family assigns distinct modes to all crossing paths.
Summing the resulting triangular bounds over cuts gives a bound on its exponent. -/
theorem pathCost_le_weight (src dst : ι → ℕ) (f : PathFamily ι b) (L : ℕ)
    (hvalid : Valid src dst f) (hdisjoint : ¬ Collision src dst f) :
    pathCost src dst L ≤ weight src dst f := by
  let active (k : ℕ) := Finset.univ.filter fun i => src i < k ∧ k ≤ dst (f.1 i)
  let mode (i : ι) := (f.2 i).val
  calc
    pathCost src dst L ≤ ∑ k ∈ Finset.Icc 1 L, ∑ i ∈ active k, mode i := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hinj : Set.InjOn mode (active k) := by
        intro i hi j hj hij
        by_contra hne
        exact hdisjoint ⟨k, i, j, hne, (Finset.mem_filter.mp hi).2,
          (Finset.mem_filter.mp hj).2, Fin.ext hij⟩
      rw [cutDemand_eq_card_crosses src dst f k hvalid]
      change (active k).card.choose 2 ≤ _
      rw [← Finset.card_image_of_injOn hinj, ← Finset.sum_image (f := fun n : ℕ => n) hinj]
      exact choose_card_two_le_sum ((active k).image mode)
    _ = ∑ k ∈ Finset.Icc 1 L, ∑ i : ι,
        if src i < k ∧ k ≤ dst (f.1 i) then mode i else 0 := by
      simp only [active, Finset.sum_filter]
    _ = ∑ i : ι, ∑ k ∈ Finset.Icc 1 L,
        if src i < k ∧ k ≤ dst (f.1 i) then mode i else 0 := Finset.sum_comm
    _ ≤ weight src dst f := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_filter]
      have hsubset : (Finset.Icc 1 L).filter (fun k => src i < k ∧ k ≤ dst (f.1 i)) ⊆
          Finset.Ioc (src i) (dst (f.1 i)) :=
        fun _ hk => Finset.mem_Ioc.mpr (Finset.mem_filter.mp hk).2
      calc
        _ ≤ ∑ _ ∈ Finset.Ioc (src i) (dst (f.1 i)), mode i :=
          Finset.sum_le_sum_of_subset hsubset
        _ = _ := by simp [mode, Nat.mul_comm]

end LambertGap.Origin
