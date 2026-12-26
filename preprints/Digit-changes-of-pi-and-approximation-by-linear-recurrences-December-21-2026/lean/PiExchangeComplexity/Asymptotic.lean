import PiExchangeComplexity.Optimize
import PiExchangeComplexity.DigitCounts

namespace PiExchange
open Filter Real Finset

theorem digit_lower (tupleExclusion : Exclusion) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, 2 ≤ b →
      c*F N ≤ changes b N := by
  obtain ⟨C,c,ev⟩ := optimize 1 5 (by decide)
  refine ⟨1/(36*C),by positivity,?_⟩
  filter_upwards [ev,eventually_ge_atTop 1] with N h n
  intro b hb
  obtain ⟨a,ha,cap,est⟩ := h
  have big : 32 ≤ H a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have dn := finiteChanges tupleExclusion a b N hb big n
  have ht : H a ≤ 18*(H a/9) := by omega
  have jt : Nat.log 2 N ≤ 2*(Nat.log 2 N-dim a*ell a) := by omega
  have le : H a * Nat.log 2 N ≤ 36 * changes b N := by
    refine (Nat.mul_le_mul ht jt).trans ?_
    rw [show 18*(H a/9)*(2*(Nat.log 2 N-dim a*ell a)) =
      36*(H a/9*(Nat.log 2 N-dim a*ell a)) by ring]
    exact Nat.mul_le_mul_left _ dn
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  have ler : (H a:ℝ)*Nat.log 2 N ≤ 36*(changes b N:ℝ) := by exact_mod_cast le
  linarith [mul_le_mul_of_nonneg_left ler c.le]

theorem other_digits (tupleExclusion : Exclusion) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, 2 ≤ b →
      ∀ d, c*F N ≤ different b N d := by
  obtain ⟨c,hc,ev⟩ := digit_lower tupleExclusion
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [ev] with N h
  intro b hb d
  have h' : (changes b N:ℝ) ≤ 2*(different b N d:ℝ) := by
    exact_mod_cast different_lower b N d
  linarith [h b hb]

theorem nonzero_digits (tupleExclusion : Exclusion) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, 2 ≤ b →
      c*F N ≤ ((range N).filter fun n => digit b n ≠ 0).card := by
  obtain ⟨c,hc,ev⟩ := other_digits tupleExclusion
  exact ⟨c,hc,ev.mono fun _ h b hb => h b hb 0⟩

theorem binary_digits (tupleExclusion : Exclusion) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, d < 2 →
      c*F N ≤ ((range N).filter fun n => digit 2 n = d).card := by
  obtain ⟨c,hc,ev⟩ := other_digits tupleExclusion
  refine ⟨c,hc,?_⟩
  filter_upwards [ev] with N h
  intro d hd
  have eq : ((range N).filter fun n => digit 2 n = d) =
      ((range N).filter fun n => digit 2 n ≠ 1-d) := by
    apply filter_congr
    intro n _
    have : digit 2 n < 2 := Nat.mod_lt _ (by decide)
    omega
  rw [eq]
  exact h 2 le_rfl (1-d)

end PiExchange
