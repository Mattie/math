-- Exponent definitions adapted from OpenAI math for Lean 4.37.0 (Apache-2.0). See NOTICE.
module

public import Mathlib

@[expose] public section

/-!
The rational-shift statement uses the reduced-denominator definition of
irrationality exponent from OpenAI/math, PiExponent/Statement.lean (Apache-2.0).
The cutoff is included in both bounds. All constants may depend on ε.
-/

namespace OAI.PiExponent

def GoodRationalApproximations (x ν : ℝ) : Set ℚ :=
  {r | 2 ≤ r.den ∧ 0 < |x - (r : ℝ)| ∧ |x - (r : ℝ)| < (r.den : ℝ) ^ (-ν)}

def ApproximationExponents (x : ℝ) : Set ℝ :=
  {ν | 0 < ν ∧ (GoodRationalApproximations x ν).Infinite}

noncomputable def irrationalityExponent (x : ℝ) : ℝ := sSup (ApproximationExponents x)

end OAI.PiExponent

namespace SmallDivisors

def HasTwoSidedTail (f : ℕ → ℝ) (e : ℝ) : Prop :=
  Summable (fun k : ℕ => f (1 + k)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ N : ℕ, 0 < N →
        c * (N : ℝ) ^ (e - ε) ≤ (∑' k : ℕ, f (N + k)) ∧
        (∑' k : ℕ, f (N + k)) ≤ C * (N : ℝ) ^ (e + ε)

noncomputable def sineTerm (α : ℝ) (β : ℚ) (s t : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (-s) * |Real.sin (Real.pi * ((n : ℝ) * α - (β : ℝ)))| ^ (-t)

theorem sine_hasTwoSidedTail_of_irrationalityExponent_eq_two {α : ℝ}
    (hα : Irrational α) (hμ : OAI.PiExponent.irrationalityExponent α = 2)
    (β : ℚ) {s t : ℝ} (ht : 0 < t) (hs : max 1 t < s) :
    HasTwoSidedTail (sineTerm α β s t) (max 1 t - s) := by sorry

theorem flint_hills_tail :
    HasTwoSidedTail (fun n : ℕ => 1 / ((n : ℝ) ^ 3 * Real.sin n ^ 2)) (-1) := by sorry

theorem cookson_hills_tail :
    HasTwoSidedTail (fun n : ℕ => 1 / ((n : ℝ) ^ 3 * Real.cos n ^ 2)) (-1) := by sorry

end SmallDivisors
