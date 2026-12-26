import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

open Finset Filter
open scoped Topology

namespace PiClose

noncomputable section

private theorem cutoff_indicator_tail {p : ℕ → ℝ} (hs : Summable p)
    (hp : ∀ j, 0 ≤ p j) (k : ℕ) :
    Summable (fun j => if k ≤ j then p j else 0) ∧
      (∑' j, if k ≤ j then p j else 0) = ∑' j, p (j+k) := by
  classical
  let f (j : ℕ) := if k ≤ j then p j else 0
  have hf : Summable f := hs.of_nonneg_of_le
    (fun j => by dsimp [f]; split <;> simp_all)
    (fun j => by dsimp [f]; split <;> simp_all)
  have hz : ∑ j ∈ range k, f j = 0 := by
    apply sum_eq_zero
    intro j hj
    simp [f, Nat.not_le_of_gt (mem_range.1 hj)]
  refine ⟨hf, ?_⟩
  change (∑' j, f j) = _
  rw [← hf.sum_add_tsum_nat_add k, hz, zero_add]
  exact tsum_congr (fun j => by simp [f])

theorem cutoff_geom_tail {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (j : ℕ) :
    Summable (fun n : ℕ => if j ≤ n then q^n else 0) ∧
      (∑' n : ℕ, if j ≤ n then q^n else 0) = q^j / (1-q) := by
  have hnorm : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq] using hq'
  obtain ⟨hs, ht⟩ := cutoff_indicator_tail
    (summable_geometric_of_norm_lt_one hnorm) (fun _ => by positivity) j
  refine ⟨hs, ht.trans ?_⟩
  have hp (n : ℕ) : q^(n+j) = q^j * q^n := by rw [pow_add, mul_comm]
  simp_rw [hp]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm, div_eq_mul_inv]

theorem cutoff_geom_first_tail {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (j : ℕ) :
    Summable (fun n : ℕ => if j ≤ n then (n : ℝ)*q^n else 0) ∧
      (∑' n : ℕ, if j ≤ n then (n : ℝ)*q^n else 0) =
        (q^j / (1-q)) * ((j : ℝ)+q/(1-q)) := by
  have hnorm : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq] using hq'
  have hg := summable_geometric_of_norm_lt_one hnorm
  have hw := (hasSum_coe_mul_geometric_of_norm_lt_one' hnorm).summable
  obtain ⟨hs, ht⟩ := cutoff_indicator_tail hw (fun _ => by positivity) j
  refine ⟨hs, ht.trans ?_⟩
  have hpt (n : ℕ) : ((n+j : ℕ) : ℝ) * q^(n+j) =
      q^j * ((n : ℝ)*q^n + (j : ℝ)*q^n) := by
    rw [Nat.cast_add, pow_add]
    ring
  simp_rw [hpt]
  rw [tsum_mul_left, hw.tsum_add (hg.mul_left _), tsum_mul_left,
    tsum_geometric_of_norm_lt_one hnorm, tsum_coe_mul_geometric_of_norm_lt_one hnorm]
  field_simp [show 1-q ≠ 0 by linarith]
  ring

end

end PiClose
