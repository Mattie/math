-- Adapted for Lean 4.35 module visibility from OpenAI math 2c4c41bc28c6b9ea621a8ca587988cfff55c269c (Apache-2.0).
module

public import Mathlib.Tactic.FinCases
public import OAI.NumberTheory.Catalan.FiniteMatrices.FixedCanonicalModularForm
public import OAI.NumberTheory.Catalan.FiniteMatrices.FixedLiteralBaseRelationsRows0To1

@[expose] public section


namespace OAI

section

noncomputable section
namespace InternalCatalan

theorem fixedIntegerBaseCanonical_mod_row_48 (k : Fin 48) :
    (fixedIntegerBaseCanonical (48 : Fin 49) k : ZMod 101) =
      fixedLiteralBaseMod (48 : Fin 49) k := by
  rw [fixedIntegerBaseCanonical_mod_coefficients]
  revert k
  decide +kernel

end InternalCatalan

end

end

end OAI
