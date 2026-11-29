import SmallDivisors.TailBasic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Comparing series tails

Each tail includes the term at its cutoff. The bounds include summability
because Lean's infinite sum defaults to zero for a nonsummable real series.
-/

namespace SmallDivisors

/-- Constants may depend on the power slack but are uniform over all positive
integer cutoffs. -/
def HasTwoSidedTail (f : ℕ → ℝ) (e : ℝ) : Prop :=
  Summable (fun k : ℕ => f (1 + k)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ N : ℕ, 0 < N →
        c * (N : ℝ) ^ (e - ε) ≤ (∑' k : ℕ, f (N + k)) ∧
        (∑' k : ℕ, f (N + k)) ≤ C * (N : ℝ) ^ (e + ε)

theorem summable_tail_of_summable_one {f : ℕ → ℝ}
    (hf : Summable (fun k : ℕ => f (1 + k))) (N : ℕ) :
    Summable (fun k : ℕ => f (N + k)) := by
  have h0 : Summable f := (summable_nat_add_iff 1).mp (by simpa only [Nat.add_comm] using hf)
  exact h0.comp_injective (show Function.Injective (fun k : ℕ => N + k) by
    intro a b hab
    exact Nat.add_left_cancel hab)

/-- Multiplication by fixed positive constants on both sides preserves a
tail exponent. The comparison only needs to hold at positive indices. -/
theorem HasTwoSidedTail.of_comparison {f g : ℕ → ℝ} {e a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hf : HasTwoSidedTail f e)
    (hfg : ∀ n : ℕ, 0 < n → a * f n ≤ g n ∧ g n ≤ b * f n)
    (hg : ∀ n : ℕ, 0 ≤ g n) : HasTwoSidedTail g e := by
  have hsum (N : ℕ) (hN : 0 < N) : Summable (fun k : ℕ => g (N + k)) :=
    Summable.of_nonneg_of_le (fun k => hg (N + k))
      (fun k => (hfg (N + k) (by omega)).2)
      ((summable_tail_of_summable_one hf.1 N).mul_left b)
  refine ⟨hsum 1 (by decide), ?_⟩
  intro ε hε
  obtain ⟨c, C, hc, hC, h⟩ := hf.2 ε hε
  refine ⟨a * c, b * C, mul_pos ha hc, mul_pos hb hC, fun N hN => ?_⟩
  have hfN := summable_tail_of_summable_one hf.1 N
  have hlow : (∑' k : ℕ, a * f (N + k)) ≤ (∑' k : ℕ, g (N + k)) :=
    (hfN.mul_left a).tsum_le_tsum (fun k => (hfg (N + k) (by omega)).1) (hsum N hN)
  have hupp : (∑' k : ℕ, g (N + k)) ≤ (∑' k : ℕ, b * f (N + k)) :=
    (hsum N hN).tsum_le_tsum (fun k => (hfg (N + k) (by omega)).2) (hfN.mul_left b)
  rw [tsum_mul_left] at hlow hupp
  exact ⟨(by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (h N hN).1 ha.le).trans hlow),
    hupp.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h N hN).2 hb.le)⟩

theorem sine_hasTwoSidedTail_of_distance {α : ℝ} (hα : HasPowerLowerBound α)
    (β : ℚ) (s : ℝ) {t : ℝ} (ht : 0 < t) {e : ℝ}
    (h : HasTwoSidedTail (distanceTerm α β s t) e) :
    HasTwoSidedTail (sineTerm α β s t) e :=
  h.of_comparison
    (Real.rpow_pos_of_pos Real.pi_pos _) (Real.rpow_pos_of_pos (by norm_num) _)
    (fun _ hn => sineTerm_comparison hα β s ht hn) (sineTerm_nonneg α β s t)

end SmallDivisors
