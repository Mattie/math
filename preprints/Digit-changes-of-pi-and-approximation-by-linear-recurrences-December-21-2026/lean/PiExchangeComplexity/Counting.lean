/- Adapted from Mick Darling, PiExchangeComplexity, ebcafabf (Apache-2.0).
The ordinary count now costs H³ log²(2H). -/
import PiExchangeComplexity.Ordinary
import Mathlib.Data.Set.Card

namespace PiExchange
open Real

theorem ordinaryFinite (ex : Exclusion) (a : ℕ) : {x | Ordinary a x}.Finite := by
  by_contra h
  obtain ⟨s,hs,hcard⟩ := Set.Infinite.exists_subset_card_eq h
    (18*H a + dim a*ell a*(4*H a)+1)
  exact (Nat.not_succ_le_self _) (hcard ▸ ordinaryCount ex a s fun _ hx => hs hx)

/-- Effective constant in the ordinary approximation count. -/
theorem ordinaryLogBound (ex : Exclusion) (a : ℕ) :
    ({x | Ordinary a x}.ncard : ℝ) ≤
      ((18 + 964*409600)*12^2) * (H a:ℝ)^3 * (log (2*H a))^2 := by
  have fin := ordinaryFinite ex a
  have count := ordinaryPolynomial ex a fin.toFinset (fun _ h => fin.mem_toFinset.mp h)
  rw [← Set.ncard_eq_toFinset_card _ fin] at count
  have bound : ({x | Ordinary a x}.ncard : ℝ) ≤
      18*H a + 964*409600*((a:ℝ)+6)^2*(H a:ℝ)^3 := by exact_mod_cast count
  have hp : (1:ℝ) ≤ H a := by exact_mod_cast (show 1 ≤ H a from Hpos a)
  have small : (H a:ℝ) ≤ ((a:ℝ)+6)^2*(H a:ℝ)^3 :=
    (le_self_pow₀ hp (by decide : (3:ℕ) ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) a])))
  have gap : (a:ℝ)+6 ≤ 12*log (2*H a) := by
    rw [H,Nat.cast_pow,Nat.cast_ofNat, ← pow_succ',Real.log_pow]
    push_cast
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α:=ℝ) a]
  calc
    _ ≤ (18 + 964*409600)*((a:ℝ)+6)^2*(H a:ℝ)^3 := by linarith only [bound,small]
    _ ≤ (18 + 964*409600)*(12*log (2*H a))^2*(H a:ℝ)^3 := by gcongr
    _ = _ := by ring

end PiExchange
