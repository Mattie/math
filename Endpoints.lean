module

public import Sharp
public import Second
public import Truncate

@[expose] public section

namespace Multiplicity
open Filter

variable (p : ℕ) [Fact p.Prime] (n : ℕ) (α : ℝ)

/-- Remaining polynomial estimate of Section 5. -/
def upperPolynomial : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
    ∀ k ∈ polynomialCounts p n α m, ∀ g, IsGreatest (scores p α m) g →
      saving n m k ≤ g + C * Real.log (Real.log m)

/-- Remaining polynomial estimate of Section 6. -/
def secondUpperPolynomial : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop,
  let b := p ^ j
  let e := ⌈2 * α * b⌉₊
  let m := p ^ e + b
  ∀ k ∈ polynomialCounts p 3 α m, saving 3 m k ≤ ((e:ℝ)+2*j)/α-b+C

theorem theoremOne_of_upper (h : 2 ≤ n → 0 < α → upperPolynomial p n α) :
    theoremOne p n α := by
  intro hn ha
  refine ⟨?_,fun hn' => sharp_all p hn' ha⟩
  obtain ⟨C,hc,hC⟩ := lower_estimate p hn ha
  obtain ⟨D,_,hD⟩ := h hn ha
  refine ⟨max C D,hc.trans_le (le_max_left _ _),?_⟩
  have hlim := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [hC,hD,hlim.eventually (eventually_ge_atTop 0)] with m hm hU h0
  obtain ⟨k,g,hk,hg,hl⟩ := hm
  rw [← polynomial_reduction] at hU
  refine ⟨k,g,hk,hg,(sub_le_sub_left (le_max_left C D) g).trans hl,?_⟩
  exact (hU k hk.1 g hg).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_right C D) h0) _)

theorem theoremTwo_of_upper (h : 0 < α → secondUpperPolynomial p α) :
    theoremTwo p α := by
  intro ha
  obtain ⟨C,hc,hC⟩ := second_lower p ha
  obtain ⟨D,_,hD⟩ := h ha
  refine ⟨max C D,hc.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hC,hD] with j hj hU
  dsimp only at hj hU ⊢
  obtain ⟨k,hk,hl⟩ := hj
  rw [← polynomial_reduction] at hU
  have hu := hU k hk.1
  exact ⟨k,hk,abs_le.mpr ⟨by linarith [le_max_left C D],by linarith [le_max_right C D]⟩⟩

#print axioms theoremOne_of_upper
#print axioms theoremTwo_of_upper
end Multiplicity
