module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

/-! Prefix sums of source rows and a bound for their sum over cuts. -/

namespace LambertGap.Origin

open scoped BigOperators

variable {n : ℕ}

/-- The sum of the row values whose indices are below the given cutoff. -/
def prefixSum (s : Fin n → ℕ) (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m), s i

theorem prefixSum_mono (s : Fin n → ℕ) : Monotone (prefixSum s) := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.trans_le hab⟩

private theorem prefixSum_eq_sum_castLE (s : Fin n → ℕ) {m : ℕ} (hm : m ≤ n) :
    prefixSum s m = ∑ i : Fin m, s (Fin.castLE hm i) := by
  have hmap : (Finset.univ : Finset (Fin m)).map (Fin.castLEEmb hm) =
      Finset.univ.filter (fun i : Fin n => i.val < m) := by
    ext i
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.castLEEmb_apply, ← Set.mem_range, Fin.range_castLE, Set.mem_ofPred_eq]
  rw [prefixSum, ← hmap, Finset.sum_map]
  rfl

private theorem le_orderEmbedding_val {m : ℕ} (e : Fin m ↪o Fin n) (i : Fin m) :
    i.val ≤ (e i).val := by
  have hcard : (Finset.Iio i).card ≤ (Finset.Iio (e i)).card :=
    Finset.card_le_card_of_injOn e
      (fun _ hj => Finset.mem_Iio.mpr (e.strictMono (Finset.mem_Iio.mp hj))) e.injective.injOn
  simpa only [Fin.card_Iio] using hcard

/-- For increasing row values, the first `S.card` rows minimize the sum over
sets of that size. -/
theorem prefixSum_le_sum (s : Fin n → ℕ) (hs : Monotone s) (S : Finset (Fin n)) :
    prefixSum s S.card ≤ ∑ i ∈ S, s i := by
  have hS : S.card ≤ n := by simpa using Finset.card_le_univ S
  let e := S.orderEmbOfFin rfl
  calc
    prefixSum s S.card = ∑ i : Fin S.card, s (Fin.castLE hS i) := prefixSum_eq_sum_castLE s hS
    _ ≤ ∑ i : Fin S.card, s (e i) :=
      Finset.sum_le_sum fun i _ => hs (le_orderEmbedding_val e i)
    _ = ∑ i ∈ S, s i := by
      conv_rhs => rw [← S.map_orderEmbOfFin_univ rfl, Finset.sum_map]
      rfl

/-- At cut `k`, retain the cheapest prefix of as many rows as have labels at
least `k`. Its cost over all cuts through `L` is bounded by the weighted row sum. -/
theorem sum_prefixSum_le_weighted_sum (s t : Fin n → ℕ) (hs : Monotone s) (L : ℕ) :
    ∑ k ∈ Finset.Icc 1 L, prefixSum s (Finset.univ.filter fun i => k ≤ t i).card ≤
      ∑ i, s i * t i := by
  calc
    _ ≤ ∑ k ∈ Finset.Icc 1 L, ∑ i ∈ Finset.univ.filter (fun i => k ≤ t i), s i :=
      Finset.sum_le_sum fun _ _ => prefixSum_le_sum s hs _
    _ = ∑ k ∈ Finset.Icc 1 L, ∑ i : Fin n, if k ≤ t i then s i else 0 := by
      simp only [Finset.sum_filter]
    _ = ∑ i : Fin n, ∑ k ∈ Finset.Icc 1 L, if k ≤ t i then s i else 0 := Finset.sum_comm
    _ ≤ ∑ i, s i * t i := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_filter]
      have hsubset : (Finset.Icc 1 L).filter (fun k => k ≤ t i) ⊆ Finset.Ioc 0 (t i) := by
        intro k hk
        obtain ⟨hk, hlabel⟩ := Finset.mem_filter.mp hk
        exact Finset.mem_Ioc.mpr ⟨(Finset.mem_Icc.mp hk).1, hlabel⟩
      calc
        _ ≤ ∑ _ ∈ Finset.Ioc 0 (t i), s i := Finset.sum_le_sum_of_subset hsubset
        _ = s i * t i := by simp [Nat.mul_comm]

end LambertGap.Origin
