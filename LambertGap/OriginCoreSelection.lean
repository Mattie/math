module

public import LambertGap.OriginRowCost
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-! Replacing a selection of rows or columns by the least indices. -/

namespace LambertGap.Origin

variable {h N : ℕ}

/-- The rank of an entry in an increasing selection is at most its index. -/
theorem castLEEmb_le_orderEmbedding (e : Fin h ↪o Fin N) (hN : h ≤ N) (i : Fin h) :
    Fin.castLEEmb hN i ≤ e i := by
  have hcard : (Finset.Iio i).card ≤ (Finset.Iio (e i)).card :=
    Finset.card_le_card_of_injOn e
      (fun _ hj => Finset.mem_Iio.mpr (e.strictMono (Finset.mem_Iio.mp hj))) e.injective.injOn
  change i.val ≤ (e i).val
  simpa only [Fin.card_Iio] using hcard

/-- The first `h` labels are pointwise bounded by the labels of any increasing
selection of size `h`. -/
theorem leastLabels_le_selected (s : Fin N → ℕ) (hs : Monotone s)
    (e : Fin h ↪o Fin N) (hN : h ≤ N) : (s ∘ Fin.castLEEmb hN) ≤ s ∘ e :=
  fun i => hs (castLEEmb_le_orderEmbedding e hN i)

/-- At every cut, the first `h` labels have at most as many entries at or above
the cut as any increasing selection of size `h`. -/
theorem card_leastLabels_tail_le_selected (s : Fin N → ℕ) (hs : Monotone s)
    (e : Fin h ↪o Fin N) (hN : h ≤ N) (k : ℕ) :
    (Finset.univ.filter fun i => k ≤ s (Fin.castLEEmb hN i)).card ≤
      (Finset.univ.filter fun i => k ≤ s (e i)).card := by
  refine Finset.card_le_card fun i hi => ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
    (Finset.mem_filter.mp hi).2.trans (leastLabels_le_selected s hs e hN i)⟩

/-- An embedding of finite indices becomes strictly increasing after sorting its values. -/
theorem exists_sort_embedding (e : Fin h ↪ Fin N) :
    ∃ σ : Equiv.Perm (Fin h), StrictMono (e ∘ σ) :=
  ⟨Tuple.sort e, (Tuple.monotone_sort e).strictMono_of_injective
    (e.injective.comp (Tuple.sort e).injective)⟩

/-- The tail bound also holds for selections listed in arbitrary order. -/
theorem card_leastLabels_tail_le_selected_embedding (s : Fin N → ℕ) (hs : Monotone s)
    (e : Fin h ↪ Fin N) (hN : h ≤ N) (k : ℕ) :
    (Finset.univ.filter fun i => k ≤ s (Fin.castLEEmb hN i)).card ≤
      (Finset.univ.filter fun i => k ≤ s (e i)).card := by
  obtain ⟨σ, hσ⟩ := exists_sort_embedding e
  let sorted := OrderEmbedding.ofStrictMono (e ∘ σ) hσ
  calc
    _ ≤ (Finset.univ.filter fun i => k ≤ s (sorted i)).card :=
      card_leastLabels_tail_le_selected s hs sorted hN k
    _ = _ := Finset.card_equiv σ (by
      intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl)

/-- Increasing the row labels pointwise increases each prefix sum. -/
theorem prefixSum_mono_rows {s t : Fin N → ℕ} (hst : s ≤ t) (m : ℕ) :
    prefixSum s m ≤ prefixSum t m :=
  Finset.sum_le_sum fun i _ => hst i

end LambertGap.Origin
