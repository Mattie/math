module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section

namespace LambertGap

noncomputable section

def lambertValue (x : ℝ) : ℝ :=
  ∑' n : ℕ, 1 / (x ^ (n + 1) - 1)

def IrrationalityInWiderRange : Prop :=
  ∀ a b : ℕ, 0 < b → b < a → Nat.Coprime a b → b ^ 406 < a ^ 233 →
    Irrational (lambertValue ((a : ℝ) / (b : ℝ)))

theorem irrationalityInWiderRange : IrrationalityInWiderRange := by
  sorry

theorem irrational_fortySixOverNine :
    Irrational (lambertValue ((46 : ℝ) / 9)) := by
  sorry

theorem irrational_threeThirtyThreeOverTwentyEight :
    Irrational (lambertValue ((333 : ℝ) / 28)) := by
  sorry

end

end LambertGap
