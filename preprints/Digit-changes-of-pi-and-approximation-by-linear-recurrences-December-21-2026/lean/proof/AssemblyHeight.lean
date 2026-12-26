import PiExchangeComplexity.DigitCounts
import PiExchangeComplexity.Adjacent
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A height cutoff for unreduced fractions, from the existing finite exclusion. -/

namespace PiClose
open PiExchange Real Finset

theorem cubic_height (ex : Exclusion) :
    ∃ A : ℝ, ∀ (q : ℕ) (p : ℤ), 2 ≤ q → A < weight q →
      (q : ℝ) ^ (-(3:ℝ)) < |π - (p:ℝ)/q| := by
  by_contra h
  push Not at h
  choose q p hq hw herr using h
  let d : ℝ := D 0
  let a : ℕ → ℝ := Nat.rec d (fun _ t => d * weight (q t))
  have ha : a 0 = d := rfl
  have step (i : ℕ) : a (i+1) = d * weight (q (a i)) := rfl
  let u' : Fin (dim 0) → ℕ := fun i => q (a i.val)
  let p' : Fin (dim 0) → ℤ := fun i => p (a i.val)
  apply ex 0 2 le_rfl 1 zero_le_one le_rfl p' u'
  · intro i
    refine ⟨hq _, ⟨u' i, 0, by have := hq (a i.val); unfold u'; omega, by simp, by simp⟩, ?_⟩
    have ht : 1 + (1:ℝ) + u 0 = 3 := by norm_num [u, H]
    rw [ht]
    exact herr _
  · apply chainOfAdjacent
    · exact hw (a 0)
    · intro j i hij
      change d * weight (q (a j.val)) < weight (q (a i.val))
      rw [← step, hij]
      exact hw _

#print axioms cubic_height
end PiClose
