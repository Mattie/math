module

public import Saving

@[expose] public section

namespace Multiplicity
open Filter
variable {p n l : ℕ} [hp : Fact p.Prime] {α : ℝ}

def lowerEstimate (p : ℕ) [Fact p.Prime] (n : ℕ) (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
    ∃ k g, IsLeast (attainable p n α m) k ∧ IsGreatest (scores p α m) g ∧
      g - C ≤ saving n m k

theorem lower_dim (p l : ℕ) [hp : Fact p.Prime] (ha : 0 < α) :
    lowerEstimate p (l+2) α := by
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt (l+1) hp.out.one_lt
  obtain ⟨C,hC,hcap⟩ := gain_cap p ha
  refine ⟨loss l L α, by unfold loss; positivity, ?_⟩
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (4*C + 2*l + 2))
  filter_upwards [ht, eventually_ge_atTop (l+1)] with m hm hml
  obtain ⟨k,hk,_⟩ := minimum_exists p α hml
  obtain ⟨h,hh,hmax,hgain⟩ := maximizing p ha (m := m) (by omega)
  let t := max m h
  let b := t-h
  have hmt : m ≤ t := le_max_left _ _
  have hht : h ≤ t := le_max_right _ _
  have he : |(h:ℝ)-m| = ((t:ℝ)-m) + b := by
    unfold b
    rw [Nat.cast_sub hht]
    rcases le_total m h with hmh | hhm
    · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hmh)), show t = h from max_eq_right hmh]
      ring
    · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hhm)), show t = m from max_eq_left hhm]
      ring
  have hb : (b:ℝ) ≤ gain p α h := by
    rw [he] at hgain
    linarith [show (m:ℝ) ≤ t by exact_mod_cast hmt]
  have hs : gain p α h + ((b+l+1 : ℕ):ℝ) < t := by
    push_cast
    linarith [hcap h, show (h:ℝ) ≤ t by exact_mod_cast hht, show (m:ℝ) ≤ t by exact_mod_cast hmt]
  obtain ⟨i,hi⟩ := low_mem l b
  have hv := cost_lower p (lowDegrees l b) i t
  rw [hi, show t-b = h by unfold b; omega] at hv
  have H := lower_cost ha hL hml hmt hk (b := b) (v := padicValNat p h)
    (by exact_mod_cast hv) hs
  refine ⟨k,_,hk,hmax,?_⟩
  rw [score, he, gain]
  linarith

theorem lower_estimate (p : ℕ) [Fact p.Prime] (hn : 2 ≤ n) (ha : 0 < α) :
    lowerEstimate p n α := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact lower_dim p l ha

#print axioms lower_estimate
end Multiplicity
