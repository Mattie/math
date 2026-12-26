import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A per-dimension bound for the rectangular transverse slice estimate. -/
namespace PiExchange

noncomputable def rankScale (m : ℕ) (σ : ℝ) : ℝ :=
  ((m : ℝ) + 2) ^ 2 / σ

/-- The cost at any earlier index is charged against the weight at a later one.
In particular the weight at index zero need not be small. -/
structure RankSeparation {n : ℕ} (w cost : Fin n → ℝ) (R : ℝ) : Prop where
  positive : 0 < R
  cost_pos : ∀ i, 0 < cost i
  gap : ∀ i j, i < j → R * cost i < w j

theorem slice_le_rankScale {m k : ℕ} (hkm : k ≤ m + 2) (c : Fin k → ℝ)
    (σ : ℝ) (hσ : 0 < σ) (hc : ∀ i, 0 ≤ c i) :
    (k : ℝ) ^ k * (∏ i, c i) / (σ / ((m : ℝ) + 2)) ^ k ≤
      rankScale m σ ^ k * ∏ i, c i := by
  have hk : (k : ℝ) ≤ (m : ℝ) + 2 := by exact_mod_cast hkm
  have hp : 0 ≤ ∏ i, c i := Finset.prod_nonneg fun i _ => hc i
  have hfactor : (k : ℝ) / (σ / ((m : ℝ) + 2)) ≤ rankScale m σ := by
    refine (div_le_div_of_nonneg_right hk (by positivity : 0 ≤ σ / ((m : ℝ) + 2))).trans ?_
    unfold rankScale
    rw [div_div_eq_mul_div, sq]
  convert mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hfactor k) hp using 1
  simp only [div_eq_mul_inv, mul_pow, inv_pow]
  ring

end PiExchange
