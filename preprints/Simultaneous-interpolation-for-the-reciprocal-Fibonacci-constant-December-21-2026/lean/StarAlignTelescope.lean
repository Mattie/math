module

public import JetFibonacciPrefix
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section

set_option autoImplicit false

open Filter Finset
open scoped Topology BigOperators

noncomputable section

namespace FibFrame.Packed

theorem starAlign_term_identity {K : Type*} [Field K] {q u a a' b : K}
    (h₁ : (1 - q^16*u)*b = (1 + q^8*u)*a)
    (h₂ : (1 - q*u)*(1 - q^16*u)*a' = -q*(1 - q^7*u)*(1 + q^8*u)*a)
    (hden : 1 - q^16*u ≠ 0) :
    (1-q^9)*b - (1+q^8)*a = -q^8*((1-u)*a - (1-q*u)*a') := by
  apply mul_left_cancel₀ hden
  linear_combination (1-q^9)*h₁ - q^8*h₂

theorem starAlign_telescope {K : Type*} [NormedField K] [CompleteSpace K]
    {q : K} (hq : ‖q‖ < 1) {a b : ℕ → K}
    (ha : Summable a) (hb : Summable b)
    (h₁ : ∀ r, (1 - q^16*q^r)*b r = (1 + q^8*q^r)*a r)
    (h₂ : ∀ r, (1 - q*q^r)*(1 - q^16*q^r)*a (r+1) =
      -q*(1 - q^7*q^r)*(1 + q^8*q^r)*a r) :
    (1-q^9)*(∑' r, b r) = (1+q^8)*(∑' r, a r) := by
  let f (r : ℕ) := (1-q^r)*a r
  have hf₀ : f 0 = 0 := by simp [f]
  have hf : Tendsto f atTop (𝓝 0) := by
    have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
    simpa [f] using (tendsto_const_nhds.sub ht).mul ha.tendsto_atTop_zero
  have hterm (r : ℕ) : (1-q^9)*b r - (1+q^8)*a r = -q^8*(f r-f (r+1)) := by
    have hden : 1 - q^16*q^r ≠ 0 := by
      rw [← pow_add]
      intro hz
      have hz' : q^(16+r) = 1 := (sub_eq_zero.mp hz).symm
      have hlt := pow_lt_one₀ (norm_nonneg q) hq (by omega : 16+r ≠ 0)
      rw [← norm_pow, hz', norm_one] at hlt
      exact lt_irrefl 1 hlt
    simpa [f,pow_succ',mul_comm q] using starAlign_term_identity (h₁ r) (h₂ r) hden
  have hfin (n : ℕ) : (∑ r ∈ range n, ((1-q^9)*b r - (1+q^8)*a r)) = q^8*f n := by
    induction n with
    | zero => simp [hf₀]
    | succ n ih => rw [sum_range_succ,ih,hterm]; ring
  have hl : Tendsto (fun n => ∑ r ∈ range n, ((1-q^9)*b r - (1+q^8)*a r)) atTop
      (𝓝 ((1-q^9)*(∑' r, b r) - (1+q^8)*(∑' r, a r))) :=
    ((hb.hasSum.mul_left (1-q^9)).sub (ha.hasSum.mul_left (1+q^8))).tendsto_sum_nat
  have hr : Tendsto (fun n => ∑ r ∈ range n, ((1-q^9)*b r - (1+q^8)*a r)) atTop (𝓝 0) := by
    simpa [hfin] using (tendsto_const_nhds (x := q^8)).mul hf
  exact sub_eq_zero.mp (tendsto_nhds_unique hl hr)

end FibFrame.Packed
