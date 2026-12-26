import PiExchangeComplexity.Asymptotic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The first binary digit after the radix point has index zero. -/

namespace PiExchange
open Filter Finset

theorem binary_sum (N : ℕ) :
    (∑ k ∈ range N, (digit 2 k : ℝ)) =
      (((range N).filter fun k => digit 2 k = 1).card : ℝ) := by
  rw [natCast_card_filter]
  apply sum_congr rfl
  intro k _
  have h : digit 2 k < 2 := Nat.mod_lt _ (by decide)
  rcases (by omega : digit 2 k = 0 ∨ digit 2 k = 1) with e | e <;> simp [e]

theorem binary_complement_sum (N : ℕ) :
    (N : ℝ) - (∑ k ∈ range N, (digit 2 k : ℝ)) =
      (((range N).filter fun k => digit 2 k = 0).card : ℝ) := by
  rw [natCast_card_filter, ← show (∑ _k ∈ range N, (1 : ℝ)) = N by simp, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  have h : digit 2 k < 2 := Nat.mod_lt _ (by decide)
  rcases (by omega : digit 2 k = 0 ∨ digit 2 k = 1) with e | e <;> simp [e]

theorem binary_sum_bound (ex : Exclusion) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      |(∑ k ∈ range N, (digit 2 k : ℝ)) - (N : ℝ) / 2| ≤ (N : ℝ) / 2 - c * F N := by
  obtain ⟨c, hc, ev⟩ := binary_digits ex
  refine ⟨c, hc, ?_⟩
  filter_upwards [ev] with N h
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  rw [← binary_complement_sum] at h₀
  rw [← binary_sum] at h₁
  exact abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₀]⟩

theorem binary_frequency_bound (ex : Exclusion) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      |(∑ k ∈ range N, (digit 2 k : ℝ)) / N - 1/2| ≤ 1/2 - c * F N / N := by
  obtain ⟨c, hc, ev⟩ := binary_sum_bound ex
  refine ⟨c, hc, ?_⟩
  filter_upwards [ev, eventually_gt_atTop 0] with N h hp
  have hp' : (0 : ℝ) < N := by exact_mod_cast hp
  have eq : (1 : ℝ) / 2 = ((N : ℝ) / 2) / N := by field_simp
  rw [eq, ← sub_div, ← sub_div, abs_div, abs_of_pos hp']
  exact div_le_div_of_nonneg_right h hp'.le

end PiExchange
