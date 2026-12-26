import AssemblyEndpoint
import PiExchangeComplexity.TupleExclusion

/-! The digit theorem conditional solely on the mixed comparison of Section 8. -/
namespace PiClose
open PiExchange Real Filter Finset

theorem digits_of_mixed (hc : MixedComparison) :
    ∀ᶠ N : ℕ in atTop,
      (∀ b : ℕ, 2 ≤ b → (log N)^2 / 10 < (changes b N:ℝ)) ∧
      ∀ d : ℕ, d < 2 → (log N)^2 / 10 <
        (((range N).filter fun i => digit 2 i = d).card:ℝ) :=
  digits_of_exclusion_mixed tupleExclusion hc

#print axioms digits_of_mixed
#check digits_of_mixed
end PiClose
