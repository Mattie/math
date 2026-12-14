module

public import Targets
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace Multiplicity
open Filter
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {α : ℝ}

def gain (p : ℕ) (α : ℝ) (h : ℕ) : ℝ := (padicValNat p h : ℝ) / α
def score (p : ℕ) (α : ℝ) (m h : ℕ) : ℝ := gain p α h - |(h:ℝ)-m|

theorem gain_small (p : ℕ) [hp : Fact p.Prime] (ha : 0 < α) :
    ∀ᶠ h : ℕ in atTop, gain p α h ≤ (h : ℝ) / 4 := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hlog := Real.log_pos hp1
  have hε : 0 < α * Real.log p / 4 := by positivity
  have hsmall := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Real.isLittleO_log_id_atTop.def hε)
  filter_upwards [hsmall, eventually_gt_atTop 0] with h he hh
  have hpow : (p:ℝ)^padicValNat p h ≤ h := by
    exact_mod_cast (Nat.le_of_dvd hh (pow_padicValNat_dvd (p := p) (n := h)))
  have h1 := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at h1
  simp only [id_eq, Real.norm_eq_abs, Nat.abs_cast] at he
  apply (div_le_iff₀ ha).mpr
  apply le_of_mul_le_mul_right _ hlog
  exact h1.trans ((le_abs_self _).trans (he.trans (by exact le_of_eq (by ring))))

theorem gain_cap (p : ℕ) [Fact p.Prime] (ha : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℕ, gain p α h ≤ (h:ℝ)/4 + C := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (gain_small p ha)
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.range (N+1)) (gain p α)
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have h0 : 0 ≤ gain p α i := by unfold gain; positivity
  refine ⟨gain p α i,h0,fun h => ?_⟩
  rcases le_or_gt N h with hh | hh
  · exact (hN h hh).trans (le_add_of_nonneg_right h0)
  exact (hi h (Finset.mem_range.mpr (by omega))).trans (le_add_of_nonneg_left (by positivity))

theorem maximizing (p : ℕ) [Fact p.Prime] (ha : 0 < α) {m : ℕ} (hm : 1 ≤ m) :
    ∃ h : ℕ, 1 ≤ h ∧ IsGreatest (scores p α m) (score p α m h) ∧
      |(h:ℝ)-m| ≤ gain p α h := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (gain_small p ha)
  let T := Finset.Icc 1 (N+2*m)
  have hmT : m ∈ T := Finset.mem_Icc.mpr ⟨hm, by omega⟩
  obtain ⟨h,hh,hmx⟩ := Finset.exists_max_image T (score p α m) ⟨m,hmT⟩
  have h1 := (Finset.mem_Icc.mp hh).1
  have hz : 0 ≤ score p α m h := by
    apply le_trans _ (hmx m hmT)
    simp only [score, sub_self, abs_zero, sub_zero, gain]
    positivity
  refine ⟨h,h1,⟨⟨h,h1,rfl⟩,?_⟩,sub_nonneg.mp hz⟩
  rintro _ ⟨j,hj,rfl⟩
  change score p α m j ≤ _
  by_cases hj' : j ≤ N+2*m
  · exact hmx j (Finset.mem_Icc.mpr ⟨hj,hj'⟩)
  apply le_trans _ hz
  have h2 : (2:ℝ)*m < j := by exact_mod_cast (show 2*m < j by omega)
  unfold score
  linarith [hN j (by omega), le_abs_self ((j:ℝ)-m), Nat.cast_nonneg (α := ℝ) m]

end
end Multiplicity
