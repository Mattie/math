module

public import LambertGap.OriginPathCost

@[expose] public section

/-! Cut counts for intermediate paths in a selection of rectangular columns. -/

namespace LambertGap.Origin

open scoped Classical

variable {ι : Type*} {L : ℕ}

/-- A row directly selects a target when its selected column lies in the left summand. -/
def isDirect (e : ι ↪ ι ⊕ Fin L) (i : ι) : Prop :=
  ∃ a, e i = .inl a

/-- The source position of a row that selects an intermediate column. -/
def intermediateSource (e : ι ↪ ι ⊕ Fin L) (i : {i // ¬ isDirect e i}) : ℕ :=
  (e i.val).elim (fun _ => 0) Fin.val

/-- The position attached to a selected column, using `t` on direct columns. -/
def selectedIndex (t : ι → ℕ) (a : ι ⊕ Fin L) : ℕ :=
  a.elim t Fin.val

theorem exists_intermediateColumn (e : ι ↪ ι ⊕ Fin L) (i : {i // ¬ isDirect e i}) :
    ∃ z, e i.val = .inr z := by
  cases h : e i.val with
  | inl a => exact (i.property ⟨a, h⟩).elim
  | inr z => exact ⟨z, rfl⟩

theorem selectedIndex_eq_intermediateSource (e : ι ↪ ι ⊕ Fin L) (t : ι → ℕ)
    (i : {i // ¬ isDirect e i}) : selectedIndex t (e i.val) = intermediateSource e i := by
  obtain ⟨z, hz⟩ := exists_intermediateColumn e i
  simp [selectedIndex, intermediateSource, hz]

theorem intermediateSource_injective (e : ι ↪ ι ⊕ Fin L) :
    Function.Injective (intermediateSource e) := by
  intro i j hij
  obtain ⟨x, hx⟩ := exists_intermediateColumn e i
  obtain ⟨y, hy⟩ := exists_intermediateColumn e j
  have hxy : x = y := Fin.ext (by simpa [intermediateSource, hx, hy] using hij)
  exact Subtype.ext (e.injective (by rw [hx, hy, hxy]))

variable [Fintype ι]

private theorem card_filter_subtype (p q : ι → Prop) [DecidablePred p] [DecidablePred q] :
    (Finset.univ.filter (fun i : {i // p i} => q i.val)).card =
      ((Finset.univ.filter q).filter p).card := by
  calc
    _ = ((Finset.univ.filter q).subtype p).card := congrArg Finset.card (by ext i; simp)
    _ = _ := Finset.card_subtype p _

private theorem cutDemand_eq_tail_sub (src dst : ι → ℕ) (k : ℕ) :
    cutDemand src dst k = (Finset.univ.filter fun i => k ≤ dst i).card -
      (Finset.univ.filter fun i => k ≤ src i).card := by
  have hsrc := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => src i < k)
  have hdst := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => dst i < k)
  simp only [not_lt] at hsrc hdst
  unfold cutDemand
  omega

/-- Direct columns contribute the same count to both tails. The remaining
tail difference is the demand for paths from the intermediate columns. -/
theorem cutDemand_eq_selected_tail_sub (e : ι ↪ ι ⊕ Fin L) (σ : Equiv.Perm ι)
    (hσ : ∀ i a, e i = .inl a → σ i = a) (t : ι → ℕ) (k : ℕ) :
    cutDemand (intermediateSource e) (fun i => t (σ i.val)) k =
      (Finset.univ.filter fun i => k ≤ t i).card -
        (Finset.univ.filter fun i => k ≤ selectedIndex t (e i)).card := by
  let selectedTail := Finset.univ.filter fun i => k ≤ selectedIndex t (e i)
  let permutedTail := Finset.univ.filter fun i => k ≤ t (σ i)
  have hperm : permutedTail.card = (Finset.univ.filter fun i => k ≤ t i).card :=
    Finset.card_equiv σ (by simp [permutedTail])
  have hdirect : permutedTail.filter (isDirect e) = selectedTail.filter (isDirect e) := by
    ext i
    simp only [permutedTail, selectedTail, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : isDirect e i
    · obtain ⟨a, ha⟩ := hi
      have hlabel : selectedIndex t (e i) = t (σ i) := by
        rw [ha, hσ i a ha]
        rfl
      rw [hlabel]
    · simp [hi]
  have hsource : (Finset.univ.filter (fun i : {i // ¬ isDirect e i} =>
      k ≤ intermediateSource e i)).card = (selectedTail.filter fun i => ¬ isDirect e i).card := by
    simpa only [selectedIndex_eq_intermediateSource] using
      card_filter_subtype (fun i => ¬ isDirect e i) (fun i => k ≤ selectedIndex t (e i))
  have htarget : (Finset.univ.filter (fun i : {i // ¬ isDirect e i} =>
      k ≤ t (σ i.val))).card = (permutedTail.filter fun i => ¬ isDirect e i).card :=
    card_filter_subtype (fun i => ¬ isDirect e i) (fun i => k ≤ t (σ i))
  have hselected := Finset.card_filter_add_card_filter_not (s := selectedTail) (isDirect e)
  have hpermuted := Finset.card_filter_add_card_filter_not (s := permutedTail) (isDirect e)
  rw [hdirect] at hpermuted
  rw [cutDemand_eq_tail_sub, htarget, hsource, ← hperm]
  change _ = permutedTail.card - selectedTail.card
  omega

/-- Intermediate source positions are distinct, so at most `k` are below cut `k`. -/
theorem intermediateCutDemand_le_cut (e : ι ↪ ι ⊕ Fin L) (σ : Equiv.Perm ι)
    (t : ι → ℕ) (k : ℕ) : cutDemand (intermediateSource e) (fun i => t (σ i.val)) k ≤ k :=
  cutDemand_le_cut _ _ k (intermediateSource_injective e)

end LambertGap.Origin
