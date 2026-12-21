module

public import IndexDeepCredit
public import ArchVerified

@[expose] public section

/- The two sides of the selected-minor comparison, now unconditional. -/
set_option autoImplicit false
noncomputable section
open Filter FibonacciSpacing
namespace FibFrame.Gates

theorem verified_cross : crossGoal := by
  intro ε hε
  filter_upwards [index_deep_prior (by norm_num [FibonacciSpacing.Numeric.z,FibonacciSpacing.Numeric.b]) (by norm_num [FibonacciSpacing.Numeric.v,FibonacciSpacing.Numeric.u]) hε] with n hn
  obtain ⟨e,he,_,hl⟩ := hn
  exact ⟨e,he,hl⟩

theorem excludes_exceptional : ¬ Exceptional sumFib (Numeric.ν:ℝ) :=
  no_exceptional_of_estimates verified_count verified_cross verified_arch

theorem certified_estimate :
    let x : ℝ := ∑' n : ℕ, 1 / (Nat.fib (n+1) : ℝ)
    Irrational x ∧
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ q : ℕ in atTop, ∃ p : ℤ,
      x ≠ p/q ∧ |x-p/q| < (q:ℝ)^(-w)), (w:EReal)) ≤
        ((Numeric.ν : ℝ) : EReal) :=
  bound_of_cross verified_cross

theorem all_at_test_exponent :
    ∃ N : ℕ, 0 < N ∧ ∀ q : ℕ, N ≤ q → ∀ p : ℤ,
      |sumFib - (p:ℝ)/q| ≥ 1 / (q:ℝ)^(Numeric.ν:ℝ) := by
  have h := excludes_exceptional
  unfold Exceptional at h
  rw [not_frequently] at h
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨N+1,Nat.succ_pos _,fun q hq p => ?_⟩
  rw [one_div,← Real.rpow_neg (Nat.cast_nonneg _)]
  have hne : sumFib ≠ (p:ℝ)/q := by
    simpa only [sumFib, Int.cast_natCast] using certified_estimate.1.ne_rational p (q:ℤ)
  exact le_of_not_gt (fun hlt => hN q (by omega) ⟨p,hne,hlt⟩)

end FibFrame.Gates
