module

public import SquareLower

@[expose] public section

namespace Multiplicity
open Filter

def secondLower (p : ℕ) [Fact p.Prime] (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop,
  let b := p ^ j
  let e := ⌈2 * α * b⌉₊
  let m := p ^ e + b
  ∃ k, IsLeast (attainable p 3 α m) k ∧
    ((e : ℝ) + 2 * j) / α - b - C ≤ saving 3 m k

theorem second_lower (p : ℕ) [hp : Fact p.Prime] {α : ℝ} (ha : 0 < α) :
    secondLower p α := by
  obtain ⟨C,hC,hcap⟩ := gain_cap p ha
  refine ⟨(p:ℝ)^2+2+3/α,by positivity,?_⟩
  have hb : Tendsto (fun j : ℕ => (p:ℕ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt
  have hj := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_gt_atTop 1, hb.eventually (eventually_ge_atTop 2),
    (hj.comp hb).eventually (eventually_ge_atTop (2*C)),
    hj.eventually (eventually_ge_atTop (2*α)),
    hj.eventually (eventually_ge_atTop (p*α+3))] with j hj' hl hbC hja hpa
  let b := p^j
  let e := ⌈2*α*b⌉₊
  change 2*C ≤ (b:ℝ) at hbC
  obtain ⟨_,hee,_,hs⟩ := offset_size (b := b) (j := j) (e := e)
    ha hcap rfl rfl hbC 0 hl
  have hgain : (j:ℝ)/α ≤ (b:ℝ)/4+C := by
    simpa only [gain,b,padicValNat.prime_pow] using hcap b
  have hb0 : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hsmall : (j:ℝ)/α < b := by linarith
  have hje : j < e := by
    have h : (j:ℝ)/α < (e:ℝ)/α := by linarith
    exact_mod_cast (div_lt_div_iff_of_pos_right ha).mp h
  exact square_lower ha rfl hj' hje ((le_div_iff₀ ha).mpr hja)
    ((le_div_iff₀ ha).mpr (by linarith [Nat.cast_nonneg (α := ℝ) e])) hsmall hs

#print axioms second_lower
end Multiplicity
