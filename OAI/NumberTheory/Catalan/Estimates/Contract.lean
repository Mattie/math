-- Adapted for Lean 4.35 module visibility from OpenAI math 2c4c41bc28c6b9ea621a8ca587988cfff55c269c (Apache-2.0).
module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section


namespace OAI

noncomputable section

namespace InternalCatalan

def catalan : ℝ :=
  ∑' j : ℕ, (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ) ^ 2

def MainClaim : Prop := Irrational catalan

theorem mainClaim_unfold :
    MainClaim =
      Irrational (∑' j : ℕ, (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ) ^ 2) := rfl

end InternalCatalan

end

end OAI
