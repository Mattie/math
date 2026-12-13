module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Radical.NatInt

@[expose] public section
open UniqueFactorizationMonoid Real Finset

namespace PowerfulProgressions

/-- Classical abc over the positive integers in logarithmic form. -/
def ClassicalABC : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x y : ℕ, 0 < x → 0 < y → Nat.Coprime x y →
    log (↑(x+y : ℕ) : ℝ) ≤ (1+ε) * log (radical (x*y*(x+y)) : ℕ) + C

def Block (k N d : ℕ) : Prop :=
  ∀ i < k, ∀ p : ℕ, Nat.Prime p → p ∣ N + i * d → p ^ 2 ∣ N + i * d

/-- Fixed-form input for primitive positive a,b with b ≤ a.
    The constant is chosen before a and b. -/
def MarkedBound (k : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 4 → ∃ C : ℝ, ∀ a b : ℕ,
    0 < b → b ≤ a → Nat.Coprime a b →
    ((k : ℝ) - 1 - η) * log a ≤
      log (radical (b * (∏ i ∈ Finset.range k, (a + i * b))) : ℕ) + C

def Admissible (k : ℕ) (θ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, ∃ N d : ℕ,
    M < N ∧ 0 < d ∧ Block k N d ∧ (d : ℝ) ≤ C * (N : ℝ) ^ θ

theorem radical_block {k a b g : ℕ} (hg : 0 < g)
    (h : Block k (g * a) (g * b)) :
    radical (∏ i ∈ Finset.range k, (a + i * b)) ^ 2 ∣
      (∏ i ∈ Finset.range k, (a + i * b)) * radical g := by sorry

theorem weighted_spacing {k : ℕ} (hk : 4 ≤ k) (hM : MarkedBound k)
    {η : ℝ} (hη : 0 < η) (ht : η < 1 / 4) :
    ∃ C : ℝ, ∀ N d : ℕ, 0 < d → d ≤ N → Block k N d →
      (2 * (k : ℝ) - 4 - 4 * η) * log N +
      (2 * (k : ℝ) - 7 - 4 * η) * log (↑(d / Nat.gcd N d : ℕ) : ℝ) ≤
      (2 * (k : ℝ) - 3 - 4 * η) * log d + C := by sorry

theorem spacing_lower {k : ℕ} (hk : 4 ≤ k) (hM : MarkedBound k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N d : ℕ, 0 < N → 0 < d → Block k N d →
      (N : ℝ) ^ (1 - 1 / (2 * (k : ℝ) - 3) - ε) ≤ C * d := by sorry

theorem spacing_upper {k : ℕ} (hk : 4 ≤ k) :
    Admissible k (1 - 1 / (2 * (k : ℝ) - 3)) := by sorry

theorem spacing_exact {k : ℕ} (hk : 4 ≤ k) (hM : MarkedBound k) :
    IsLeast {θ : ℝ | Admissible k θ} (1 - 1 / (2 * (k : ℝ) - 3)) := by sorry

theorem marked_of_abc {k : ℕ} (hk : 2 ≤ k) (abc : ClassicalABC) : MarkedBound k := by
  sorry

theorem lower_of_abc {k : ℕ} (hk : 4 ≤ k) (abc : ClassicalABC)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N d : ℕ, 0 < N → 0 < d → Block k N d →
      (N : ℝ) ^ (1 - 1 / (2 * (k : ℝ) - 3) - ε) ≤ C * d := by
  sorry

theorem spacing_of_abc {k : ℕ} (hk : 4 ≤ k) (abc : ClassicalABC) :
    IsLeast {θ : ℝ | Admissible k θ} (1 - 1 / (2 * (k : ℝ) - 3)) := by
  sorry

end PowerfulProgressions
