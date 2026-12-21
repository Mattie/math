module

public import SmallDivisors.Approximation

public section

namespace SmallDivisors

open Filter OAI.PiExponent

/-- The period theorem takes a supremum over exponents with arbitrarily
large denominators. Above that supremum there are no strict violations
after some cutoff, even if the fractions are unreduced. -/
theorem eventualLowerBound_of_frequent_exponent {α : ℝ} (hi : Irrational α)
    (hexp : (⨆ w : ℝ, ⨆ (_ : ∃ᶠ q : ℕ in atTop, ∃ m : ℤ,
      α ≠ m / q ∧ |α - m / q| < q ^ (-w)), (w : EReal)) = 2) :
    EventualLowerBound α := by
  intro ν hν
  have hfin : ¬ ∃ᶠ q : ℕ in atTop, ∃ m : ℤ,
      α ≠ m / q ∧ |α - m / q| < q ^ (-ν) := by
    intro hf
    have hle : (ν : EReal) ≤ 2 := by
      rw [← hexp]
      exact le_iSup_of_le ν (le_iSup_of_le hf le_rfl)
    exact (not_le_of_gt hν) (EReal.coe_le_coe_iff.mp hle)
  obtain ⟨Q, hQ⟩ := eventually_atTop.1 (not_frequently.mp hfin)
  refine ⟨max Q 2, le_max_right _ _, ?_⟩
  intro p q hq
  apply le_of_not_gt
  intro he
  have hne : α ≠ (p : ℝ) / q := by
    simpa using hi.ne_rat ((p : ℚ) / q)
  exact hQ q ((le_max_left Q 2).trans hq) ⟨p, hne, he⟩

end SmallDivisors
