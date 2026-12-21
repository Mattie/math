module

public import PrimarySegment
public import PrimaryRank

@[expose] public section

namespace FibonacciPrimary
open Finset

theorem primaryPower_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    (primaryPower a).Coprime (primaryPower b) := by
  unfold primaryPower
  refine Nat.coprime_prod_left_iff.mpr fun p hp =>
    Nat.coprime_prod_right_iff.mpr fun q hq => ?_
  apply Nat.coprime_pow_primes _ _ (new_exponent ha hp).1 (new_exponent hb hq).1
  intro e
  subst q
  exact (disjoint_left.mp (newPrimes_disjoint ha hb hab)) hp hq

theorem primaryProduct_dvd {S : Finset ℕ} {x : ℕ}
    (h : ∀ d ∈ S, 0 < d ∧ primaryPower d ∣ x) : primaryProduct S ∣ x := by
  induction S using Finset.induction_on with
  | empty => simp [primaryProduct]
  | insert a S ha ih =>
    unfold primaryProduct
    rw [prod_insert ha]
    have hSa : ∀ d ∈ S, 0 < d ∧ primaryPower d ∣ x := fun d hd =>
      h d (mem_insert_of_mem hd)
    have hh := h a (mem_insert_self _ _)
    have hc : (primaryPower a).Coprime (primaryProduct S) :=
      Nat.coprime_prod_right_iff.mpr fun d hd =>
        primaryPower_coprime hh.1 (hSa d hd).1 (by rintro rfl; exact ha hd)
    exact hc.mul_dvd_of_dvd_of_dvd hh.2 (ih hSa)

end FibonacciPrimary
