module

public import ProductLast
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

namespace Multiplicity
open PowerSeries
variable {K : Type*} [NormedField K] {r : ℝ}

theorem linear_last (hr : 0 < r) (z : K) :
    Last (X - C z) r (if ‖z‖ ≤ r then 1 else 0) := by
  have hz : weight (X-C z) r 0 = ‖z‖ := by simp [weight]
  have ho : weight (X-C z) r 1 = r := by simp [weight]
  have ht (i : ℕ) (hi : 1 < i) : weight (X-C z) r i = 0 := by
    simp [weight,coeff_X,coeff_C,hi.ne',show i ≠ 0 by omega]
  split
  · rename_i h
    refine ⟨ho.symm ▸ hr,fun i => ?_,fun i hi => by rwa [ht i hi,ho]⟩
    rcases i with _|(_|i)
    · rwa [hz,ho]
    · exact le_rfl
    rw [ht _ (by omega),ho]; exact hr.le
  rename_i h
  have h' := lt_of_not_ge h
  have aux (i : ℕ) (hi : 0 < i) : weight (X-C z) r i < weight (X-C z) r 0 := by
    rw [hz]
    rcases eq_or_lt_of_le (show 1 ≤ i from hi) with h1|h1
    · rwa [← h1,ho]
    rw [ht _ h1]; exact hr.trans h'
  exact ⟨hz.symm ▸ hr.trans h', fun i => by cases i; exact le_rfl; exact (aux _ (by omega)).le,aux⟩

variable [IsUltrametricDist K]

theorem roots_last (hr : 0 < r) (s : Multiset K) :
    Last (((s.map fun z => Polynomial.X - Polynomial.C z).prod : Polynomial K) : PowerSeries K)
      r (s.filter fun z => ‖z‖ ≤ r).card := by
  induction s using Multiset.induction_on with
  | empty =>
    simpa using last_pow_C hr (one_ne_zero (α := K)) 0
  | cons z s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,Polynomial.coe_mul,Polynomial.coe_sub,
        Polynomial.coe_X,Polynomial.coe_C]
    have h := (linear_last hr z).mul ih hr
    by_cases hz : ‖z‖ ≤ r <;> simpa [hz,add_comm] using h

theorem polynomial_roots [IsAlgClosed K] (hr : 0 < r) {P : Polynomial K} (hp : P ≠ 0) :
    Last (P : PowerSeries K) r (P.roots.filter fun z => ‖z‖ ≤ r).card := by
  have h : Last (C P.leadingCoeff) r 0 := by
    simpa using last_pow_C hr (Polynomial.leadingCoeff_ne_zero.mpr hp) 0
  have he := (IsAlgClosed.splits P).eq_prod_roots
  have hl := h.mul (roots_last hr P.roots) hr
  rw [zero_add, ← Polynomial.coe_C,← Polynomial.coe_mul,← he] at hl
  exact hl

#print axioms polynomial_roots
end Multiplicity
