import PiExchangeComplexity.Scales
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds

namespace PiExchange
open Real

noncomputable def weight (q : ℕ) : ℝ := (⌈log q⌉₊ : ℝ)

def Exceptional (a b : ℕ) (δ : ℝ) (p : ℤ) (q : ℕ) : Prop :=
  2 ≤ q ∧ (∃ c n : ℕ, 1 ≤ c ∧ q = c * b ^ n ∧ (c:ℝ) ≤ (q:ℝ)^δ) ∧
  |π - (p:ℝ)/q| ≤ (q:ℝ)^(-(1+δ+u a))

def Chain (a : ℕ) (q : Fin (dim a) → ℕ) : Prop :=
  (∀ i, (D a:ℝ) < weight (q i)) ∧
  ∀ j i, j < i → (D a:ℝ)*weight (q j) < weight (q i)

/-- The finite exclusion property. -/
def Exclusion : Prop :=
  ∀ (a g : ℕ), 2 ≤ g → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
    ∀ (p : Fin (dim a) → ℤ) (q : Fin (dim a) → ℕ),
      (∀ i, Exceptional a g δ (p i) (q i)) → Chain a q → False

end PiExchange
