module

public import Parameters
public import RadialLog

@[expose] public section

namespace Multiplicity
open Real
variable {p n m k E H : ℕ} [hp : Fact p.Prime] {α A y : ℝ}

theorem ready_apply (ha : 0 < A) (ha' : A = log p * α) (h : Ready n m E A)
    (hk : k ∈ polynomialCounts p (n+2) α m) (hk' : k ≤ m)
    (z : PadicComplex p) (hz : ‖z‖ = exp y) (hy : A-2/E ≤ y) (hy' : y ≤ A-1/E)
    (hH : 0 < H) (h1 : H ≤ m+2^(n+1)*E^3) (h2 : m ≤ H+2^(n+1)*E^3)
    (hmin : FloorNorm p m (2^(n+1)*E^3) ‖(H:PadicComplex p)‖) :
    RadialResult m k (tri (n+2)) H (exp (-y)) (factor n (E^3) (2^(n+1)*E^3))
      (exp (-((padicValNat p H:ℝ)*log p))) := by
  have he := zero_lt_one.trans_le h.one
  have he' : 1 ≤ E := by exact_mod_cast h.one
  have hm := h.small
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  obtain ⟨_,hr,hb⟩ := slope_bound ha h.one h.slope hy
  have h0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have hs : 1 ≤ exp (A-y) := one_le_exp_iff.mpr (by linarith [show 0 < 1/(E:ℝ) by positivity])
  have heq : ‖z‖ * exp (-y) = 1 := by rw [hz,← exp_add,add_neg_cancel,exp_zero]
  have heq' : ‖z‖ * exp (A-y) = (p:ℝ)^α := by
    rw [hz,← exp_add,rpow_def_of_pos h0,← ha'];congr 1;ring
  have hn := polynomial_normal z (exp_pos _) hr (exp_pos _) heq heq' hk
  rw [← neg_mul,← norm_exp p H hH]
  apply normal_bound hn (exp_pos _) hr hs hk' (one_le_pow₀ he') hm hH h1 h2 hmin
    (ε := exp (-4*E))
  · rw [← exp_nat_mul,Nat.cast_pow,exp_le_exp];linarith
  · have hl := (factor_log h.big).trans_lt h.cost
    have hv := val_log p hH (show H ≤ m+m by omega) h.low h.one
    have hp' := zero_lt_one.trans_le (factor_one n (E^3) (2^(n+1)*E^3))
    rw [norm_exp p H hH,← log_lt_log_iff (mul_pos hp' (exp_pos _)) (exp_pos _),
      log_mul hp'.ne' (by positivity),log_exp,log_exp]
    linarith
  exact decay_exp hm' he h.low h.large (by linarith) h.margin
#print axioms ready_apply
end Multiplicity
