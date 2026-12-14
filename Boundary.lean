module

public import Disk

@[expose] public section

namespace Multiplicity

open PowerSeries

/-- Section 2. At radius one the two coefficients tie. Taking the first maximum
would lose all the nonzero roots of this witness. -/
theorem binomial_last (K : Type*) [NormedField K] {r t : ℕ} (h : r < t) :
    Last ((X : PowerSeries K) ^ r + X ^ t) 1 t := by
  have ht : weight ((X : PowerSeries K) ^ r + X ^ t) 1 t = 1 := by
    simp [weight, coeff_X_pow, h.ne']
  constructor
  · rw [ht]; exact zero_lt_one
  · intro j
    rw [ht]
    by_cases hr : j = r
    · subst j
      simp [weight, coeff_X_pow, h.ne]
    by_cases hj : j = t
    · subst j; exact ht.le
    simp [weight, coeff_X_pow, hr, hj]
  · intro j hj
    rw [ht]
    simp [weight, coeff_X_pow, hj.ne', (h.trans hj).ne']

#print axioms binomial_last
end Multiplicity
