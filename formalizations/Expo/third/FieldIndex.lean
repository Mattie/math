module

public import Padic
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! # The norm of a uniformizer

A finite extension of the p-adic field is proper. Its open unit ball is
also closed, so the norm attains a maximum on it. Division by powers of
a maximizer shows that every positive norm below one is a positive
integral power of this maximum.
-/

namespace Expo.Envelope

variable (p : ℕ) [Fact p.Prime] (E : IntermediateField ℚ_[p] ℂ_[p])

/-- Adjacent powers of a maximal norm leave no room for another field norm. -/
theorem norm_eq_pow_of_max {t : ℂ_[p]} (ht : t ∈ E) (ht1 : ‖t‖ < 1)
    (hmax : ∀ z : ℂ_[p], z ∈ E → ‖z‖ < 1 → ‖z‖ ≤ ‖t‖)
    {y : ℂ_[p]} (hy : y ∈ E) (hy0 : 0 < ‖y‖) (hy1 : ‖y‖ < 1) :
    ∃ e : ℕ, 1 ≤ e ∧ ‖t‖ ^ e = ‖y‖ := by
  have ht0 := hy0.trans_le (hmax y hy hy1)
  obtain ⟨e, he, hle⟩ := exists_nat_pow_near_of_lt_one hy0 hy1.le ht0 ht1
  have heq : ‖t‖ ^ e = ‖y‖ := by
    apply le_antisymm _ hle
    by_contra! hlt
    have hdiv : ‖y / t ^ e‖ < 1 := by
      rw [norm_div, norm_pow, div_lt_one (pow_pos ht0 e)]
      exact hlt
    have h := hmax (y / t ^ e) (E.div_mem hy (E.pow_mem ht e)) hdiv
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos ht0 e), ← pow_succ'] at h
    exact he.not_ge h
  refine ⟨e, ?_, heq⟩
  apply Nat.pos_of_ne_zero
  intro h
  rw [h, pow_zero] at heq
  exact hy1.ne' heq

variable [FiniteDimensional ℚ_[p] E]

/-- An element of maximal norm in the open unit ball of the extension. -/
theorem exists_norm_max :
    ∃ t : ℂ_[p], t ∈ E ∧ ‖t‖ < 1 ∧ ∀ y : ℂ_[p], y ∈ E → ‖y‖ < 1 → ‖y‖ ≤ ‖t‖ := by
  have : ProperSpace E := FiniteDimensional.proper ℚ_[p] E
  have hcompact : IsCompact (Metric.ball (0 : E) 1) :=
    (isCompact_closedBall (0 : E) 1).of_isClosed_subset
      (IsUltrametricDist.isClosed_ball _ _) Metric.ball_subset_closedBall
  obtain ⟨t, ht, hm⟩ := hcompact.exists_isMaxOn
    ⟨0, Metric.mem_ball_self zero_lt_one⟩ continuous_norm.continuousOn
  rw [Metric.mem_ball, dist_zero_right] at ht
  refine ⟨t, t.property, ht, ?_⟩
  intro y hy hy1
  apply hm (a := (⟨y, hy⟩ : E))
  rw [Metric.mem_ball, dist_zero_right]
  exact hy1

/-- The element of maximal norm in the open unit ball is a uniformizer.
The exponent giving the norm of p is its absolute ramification index. -/
theorem ramification :
    ∃ (e : ℕ) (t : ℂ_[p]), 1 ≤ e ∧ t ∈ E ∧ ‖t‖ < 1 ∧ ‖t‖ ^ e = ‖(p : ℂ_[p])‖ ∧
      ∀ y : ℂ_[p], y ∈ E → ‖y‖ < 1 → ‖y‖ ≤ ‖t‖ := by
  obtain ⟨t, ht, ht1, hmax⟩ := exists_norm_max p E
  have hp : p.Prime := Fact.out
  have hp0 : 0 < ‖(p : ℂ_[p])‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hp1 : ‖(p : ℂ_[p])‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p])]
    exact (PadicComplex.norm_extends' p (p : ℚ_[p])).trans_lt Padic.norm_p_lt_one
  obtain ⟨e, he, hpow⟩ := norm_eq_pow_of_max p E ht ht1 hmax (E.natCast_mem p) hp0 hp1
  exact ⟨e, t, he, ht, ht1, hpow, hmax⟩

end Expo.Envelope
