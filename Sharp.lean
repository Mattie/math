module

public import OffsetSize

@[expose] public section

namespace Multiplicity
open Filter

theorem sharp_dim (p l : ℕ) [hp : Fact p.Prime] {α : ℝ} (ha : 0 < α) :
    sharp p (l+3) α := by
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt (l+1+1) hp.out.one_lt
  obtain ⟨C,hC,hcap⟩ := gain_cap p ha
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hlp := Real.log_pos hp1
  let c := 1 / (2*α*(1+Real.log p))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,frequently_atTop.mpr ?_⟩
  intro N
  have hb : Tendsto (fun j : ℕ => (p:ℕ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt
  have hj := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨j,hN,hl,hbC,hbig,hjC⟩ :=
    ((hb.eventually (eventually_ge_atTop N)).and
      ((hb.eventually (eventually_ge_atTop (l+2))).and
      (((hj.comp hb).eventually (eventually_ge_atTop (2*C))).and
      ((hj.eventually (eventually_ge_atTop (Real.log ((2*α+2)*Real.log p)))).and
      (hj.eventually (eventually_ge_atTop (2*α*loss (l+1) L α))))))).exists
  let b := p^j
  let e := ⌈2*α*b⌉₊
  let m := p^e+b
  change N ≤ b at hN
  change l+2 ≤ b at hl
  change 2*C ≤ (b:ℝ) at hbC
  obtain ⟨hje,hee,hle,hsmall⟩ := offset_size (b := b) (j := j) (e := e)
    ha hcap rfl rfl hbC l hl
  have hbe : b ≤ p^e := by exact_mod_cast (show (b:ℝ) ≤ ↑(p^e:ℕ) by
    linarith [Nat.cast_nonneg (α := ℝ) b])
  have hml : l+2 ≤ m := by unfold m; omega
  obtain ⟨k,hk,_⟩ := minimum_exists p α hml
  have hg := offset_max ha hcap hbC hee hle
  have hv : (e:ℝ)+j ≤ cost p (lowDegrees (l+1) b) m := by
    exact_mod_cast (offset_cost p l hje (show l+1 ≤ p^j by change l+1 ≤ b; omega))
  have H := lower_cost ha hL hml (le_refl m) hk hv hsmall
  have hlog := offset_log (b := b) (e := e) (j := j) ha rfl rfl hbe hbig
  have hcorr : c * Real.log (Real.log (m:ℝ)) ≤ (j:ℝ)/α - loss (l+1) L α := by
    apply (mul_le_mul_of_nonneg_left hlog hc.le).trans
    change 2*α*loss (l+1) L α ≤ (j:ℝ) at hjC
    unfold c
    field_simp
    linarith
  refine ⟨m,by unfold m; omega,k,_,hk,hg,?_⟩
  rw [add_div] at H
  linarith

theorem sharp_all (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (ha : 0 < α) :
    sharp p n α := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact sharp_dim p l ha

#print axioms sharp_all
end Multiplicity
