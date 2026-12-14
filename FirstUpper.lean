module

public import ApplyRadius
public import Endpoints

@[expose] public section

namespace Multiplicity
open Real Filter
variable {p n m k E : ℕ} [hp : Fact p.Prime] {α A g : ℝ}

noncomputable def budget (n : ℕ) (A : ℝ) :=
  2*(4/A + 2*logLoss n)/A + (tri (n+2):ℝ)

theorem budget_pos (n : ℕ) (ha : 0 < A) : 0 < budget n A := by
  have := loss_nonneg n
  unfold budget
  positivity

theorem budget_le {P y : ℝ} (ha : 0 < A) (h : Ready n m E A)
    (hy : A/2 ≤ y) (hp' : log P ≤ logLoss n * log E)
    (hbound : y*((m:ℝ)-k-tri (n+2)-g) ≤ 4/A + log P) :
    saving (n+2) m k ≤ g + budget n A * log (log m) := by
  have hy0 : 0 < y := by linarith
  have hp := hp'.trans (mul_le_mul_of_nonneg_left h.high (loss_nonneg n))
  have hl : 4/A + log P ≤ (4/A+2*logLoss n)*log (log m) := by
    linarith only [hp,le_mul_of_one_le_right (by positivity : 0 ≤ 4/A) h.logs]
  let b := 2*(4/A + 2*logLoss n)/A
  have hb : 0 < b := by have := loss_nonneg n;unfold b;positivity
  have he : (m:ℝ)-k-tri (n+2)-g ≤ b*log (log m) := by
    apply le_of_mul_le_mul_left _ hy0
    apply (hbound.trans hl).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hy
      (mul_nonneg hb.le (zero_le_one.trans h.logs)))
    unfold b;exact le_of_eq (by field_simp)
  have ht := le_mul_of_one_le_right (Nat.cast_nonneg (tri (n+2)) : (0:ℝ) ≤ _) h.logs
  change saving (n+2) m k ≤ g + (b+(tri (n+2):ℝ))*log (log m)
  unfold saving
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem upper_ready (hα : 0 < α) (ha : 0 < A) (ha' : A = log p * α) (h : Ready n m E A)
    (hk : k ∈ polynomialCounts p (n+2) α m) (hg : IsGreatest (scores p α m) g) :
    saving (n+2) m k ≤ g + budget n A * log (log m) := by
  have hm := h.small
  have hg0 : 0 ≤ g := by
    have h' := hg.2 (show score p α m m ∈ scores p α m from ⟨m,show 1 ≤ m by omega,rfl⟩)
    simp only [score,gain,sub_self,abs_zero,sub_zero] at h'
    exact le_trans (by positivity) h'
  by_cases hk' : k ≤ m
  · obtain ⟨H,hH,h1,h2,hmin⟩ := floor_exists p _ _ hm
    have he := zero_lt_one.trans_le h.one
    obtain ⟨y,z,hy,hy',hz⟩ := radius_between p (show A-2/E < A-1/E from
      sub_lt_sub_left (div_lt_div_of_pos_right (by norm_num) he) _)
    have hr := ready_apply ha ha' h hk hk' z hz hy.le hy'.le hH h1 h2 hmin
    have hy0 := (slope_bound ha h.one h.slope hy.le).1
    have hl := radial_log (zero_lt_one.trans_le (factor_one _ _ _)) hr
    have hv := val_log p hH (show H ≤ m+m by omega) h.low h.one
    have hv0 := mul_nonneg (Nat.cast_nonneg (padicValNat p H) : (0:ℝ) ≤ _) (log_prime p).le
    refine budget_le ha h hy0 (factor_log h.big)
      (radial_save ha he hy0 (by linarith) hv0 hv hg0 ?_ hl)
    have h' := hg.2 (show score p α m H ∈ scores p α m from ⟨H,hH,rfl⟩)
    rw [ha',mul_comm _ (log p),mul_div_mul_left _ _ (log_prime p).ne']
    exact h'
  have ht := mul_nonneg (budget_pos n ha).le (zero_le_one.trans h.logs)
  have hmk : (m:ℝ) ≤ k := by exact_mod_cast (show m ≤ k by omega)
  unfold saving;push_cast;linarith [Nat.cast_nonneg (α := ℝ) n]
end Multiplicity
