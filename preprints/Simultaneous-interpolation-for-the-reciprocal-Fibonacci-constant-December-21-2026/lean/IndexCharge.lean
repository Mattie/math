module

public import IndexFiltration
public import Mathlib.Data.Nat.GCD.BigOperators

@[expose] public section

namespace FibonacciSpacing

variable {G H F : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup F]

/-- Divisibility already supplied by an injective endomorphism is retained
when an extra congruence holds on its inverse image. -/
theorem index_mul_charge (L : AddSubgroup G) (a : H →+ G) (ha : Function.Injective a)
    (hL : L ≤ a.range) (q : H →+ F) (hq : Function.Surjective q)
    (h : L.comap a ≤ q.ker) :
    Nat.card F * a.range.index ∣ L.index := by
  have hm : (L.comap a).map a = L := by
    rw [AddSubgroup.map_comap_eq, inf_of_le_right hL]
  have hk : q.ker.index = Nat.card F := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hq, AddSubgroup.card_top]
  have hd := AddSubgroup.index_dvd_of_le h
  rw [hk] at hd
  rw [← hm, AddSubgroup.index_map_of_injective _ ha]
  exact mul_dvd_mul_right hd _

/-- Separate congruences at distinct primes can all be charged after the
original divisibility. The residue degrees and the number of independent
coordinates determine each prime exponent. -/
theorem index_multi_charge {I : Type*} (s : Finset I) (m : I → ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (m i) (m j))
    (L : AddSubgroup G) (a : H →+ G) (ha : Function.Injective a)
    (hL : L ≤ a.range) (h : ∀ i ∈ s, m i ∣ (L.comap a).index) :
    (∏ i ∈ s, m i) * a.range.index ∣ L.index := by
  have hm : (L.comap a).map a = L := by
    rw [AddSubgroup.map_comap_eq, inf_of_le_right hL]
  have hh : (∏ i ∈ s, m i) ∣ (L.comap a).index := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
      · apply Nat.Coprime.prod_right
        intro j hj
        exact hcop i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
          (fun e => hi (e ▸ hj))
      · exact h i (Finset.mem_insert_self _ _)
      · exact ih (fun j hj k hk hne =>
          hcop j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hne)
          (fun j hj => h j (Finset.mem_insert_of_mem hj))
  rw [← hm, AddSubgroup.index_map_of_injective _ ha]
  exact mul_dvd_mul_right hh _

end FibonacciSpacing
