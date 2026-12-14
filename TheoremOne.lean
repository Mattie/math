module

public import FirstUpper
public import Bridge

@[expose] public section

namespace Multiplicity
open Filter Real

theorem upper_polynomial (p n : ℕ) [Fact p.Prime] (α : ℝ) (hn : 2 ≤ n) (ha : 0 < α) :
    upperPolynomial p n α := by
  obtain ⟨n,rfl⟩ : ∃ j, n = j+2 := ⟨n-2,by omega⟩
  have hA := mul_pos (log_prime p) ha
  refine ⟨budget n (log p*α),budget_pos n hA,?_⟩
  filter_upwards [ready n _ hA] with m h k hk g hg
  exact upper_ready ha hA rfl h hk hg

theorem theorem_one (p n : ℕ) [Fact p.Prime] (α : ℝ) :
    theoremOne p n α :=
  theoremOne_of_upper p n α (upper_polynomial p n α)

theorem geometric_one (p n : ℕ) [Fact p.Prime] (α : ℝ) (hn : 2 ≤ n) (ha : 0 < α) :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      ∃ k g, IsLeast (geometricCounts p n α m) k ∧ IsGreatest (scores p α m) g ∧
        g - C ≤ saving n m k ∧ saving n m k ≤ g + C * log (log m)) ∧
    (3 ≤ n → ∃ c : ℝ, 0 < c ∧ ∃ᶠ m : ℕ in atTop,
      ∃ k g, IsLeast (geometricCounts p n α m) k ∧ IsGreatest (scores p α m) g ∧
        g + c * log (log m) ≤ saving n m k) := by
  simp_rw [geometric_counts p n ha]
  exact theorem_one p n α hn ha

#print axioms geometric_one
#print axioms upper_polynomial
#print axioms theorem_one
end Multiplicity
