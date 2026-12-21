module

public import Mathlib
import OAI.NumberTheory.Transcendence.CurvePeriods.PolynomialApproximation

public section

namespace CurvePeriodReplay

open Filter
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.CurvePeriods

private theorem pi_zpow_data (F : IntermediateField ℚ ℝ) (hp : Real.pi ∈ F)
    (ht : Transcendental ℚ Real.pi) (n : ℤ) (hn : n ≠ 0) :
    Real.pi ^ n ∈ F ∧ Irrational (Real.pi ^ n) := by
  cases n with
  | ofNat k =>
    have hk : 0 < k := Nat.pos_of_ne_zero (fun e => hn (by subst k; rfl))
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact ⟨pow_mem hp k, (ht.pow hk).irrational⟩
  | negSucc k =>
    rw [zpow_negSucc]
    exact ⟨inv_mem (pow_mem hp _), (ht.pow (Nat.succ_pos k)).irrational.inv⟩

theorem pi_zpow_exponent (n : ℤ) (hn : n ≠ 0) :
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ q : ℕ in atTop, ∃ m : ℤ,
      Real.pi ^ n ≠ m / q ∧ |Real.pi ^ n - m / q| < q ^ (-w)), (w : EReal)) = 2 := by
  obtain ⟨hm, hi⟩ := pi_zpow_data PeriodReal Approx.PiPeriod.assembled
    Approx.PiTranscendental.assembled n hn
  exact real_curve_period_approximation.irrational _ hm hi

end CurvePeriodReplay
