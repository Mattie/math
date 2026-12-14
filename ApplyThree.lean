module

public import Sequence
public import NormalThree

@[expose] public section

namespace Multiplicity
open Real
variable {p k b e E : ℕ} [hp : Fact p.Prime] {α A y : ℝ}

omit hp in
theorem prepared_gap (ha : 0 < A) (h : Prepared p b e E A)
    (hy : A-2/E ≤ y) : (A-y)*b ≤ 1/A := by
  have he := zero_lt_one.trans_le h.ok.one
  apply le_trans (mul_le_mul_of_nonneg_right (by linarith : A-y ≤ 2/E) (Nat.cast_nonneg b))
  rw [div_mul_eq_mul_div,div_le_div_iff₀ he ha]
  linarith [h.lb]

set_option maxHeartbeats 900000 in
theorem apply_three (ha : 0 < A) (ha' : A = log p*α) (hp' : Prepared p b e E A)
    (hk : k ∈ polynomialCounts p 3 α (p^e+b)) (hk' : k+3+b ≤ p^e+b)
    (z : PadicComplex p) (hz : ‖z‖ = exp y) (hy : A-2/E ≤ y) (hy' : y ≤ A-1/E) :
    (y-1/b)*((↑(p^e:ℕ):ℝ)+2*b-k-3) ≤ (e:ℝ)*log p + 2*log b + 6 := by
  let h := hp'.ok
  have hb0 := hp'.hb
  have he := zero_lt_one.trans_le h.one
  have he' : 1 ≤ E := by exact_mod_cast h.one
  have hm := h.small
  have hH := pow_pos hp.out.pos e
  have hm' : 1 ≤ (↑(p^e+b:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ p^e+b by omega)
  obtain ⟨hy0,hr,hb⟩ := slope_bound ha h.one h.slope hy
  have h0 : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  have hs : 1 ≤ exp (A-y) := one_le_exp_iff.mpr (by linarith [show 0 < 1/(E:ℝ) by positivity])
  have heq : ‖z‖ * exp (-y) = 1 := by rw [hz,← exp_add,add_neg_cancel,exp_zero]
  have heq' : ‖z‖ * exp (A-y) = (p:ℝ)^α := by
    rw [hz,← exp_add,rpow_def_of_pos h0,← ha'];congr 1;ring
  have hn := polynomial_normal z (exp_pos _) hr (exp_pos _) heq heq' hk
  have hgap := prepared_gap ha hp' hy
  have hwidth : exp (-y) ≤ exp (-1/(b:ℝ)) := by
    have hx := hp'.large
    rw [div_le_iff₀ ha] at hx
    rw [exp_le_exp,neg_div,neg_le_neg_iff,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hy0 (Nat.cast_nonneg b)]
  have hnrm : ‖((p^e:ℕ):PadicComplex p)‖ = exp (-((e:ℝ)*log p)) := by
    rw [norm_exp p _ hH,padicValNat.prime_pow,neg_mul]
  let L := factor 1 (E^3) (4*E^3)
  have hL : 1 ≤ L := factor_one _ _ _
  have hcost : log L ≤ logLoss 1 * log E := factor_log h.big
  have ht := short_error h.one hb0 hp'.near hp'.small hp'.big hp'.ub hcost
  obtain ⟨hsmall,htiny⟩ := tiny_bound hb0 ha hL hgap hp'.right ht
  have hε : L * exp (-4*E) < ‖((p^e:ℕ):PadicComplex p)‖ := by
    have hl := hcost.trans_lt h.cost
    have hv := val_log p hH (show p^e ≤ (p^e+b)+(p^e+b) by omega) h.low h.one
    have hp0 := zero_lt_one.trans_le hL
    rw [norm_exp p _ hH,← log_lt_log_iff (mul_pos hp0 (exp_pos _)) (exp_pos _),
      log_mul hp0.ne' (by positivity),log_exp,log_exp]
    linarith
  have hu : ‖((p^e:ℕ):PadicComplex p)‖ ≤ (exp (-y)^b)^2 := by
    rw [hnrm,← exp_nat_mul,← exp_nat_mul,exp_le_exp]
    push_cast
    have hyA : y ≤ A := by linarith [show 0 < 1/(E:ℝ) by positivity]
    linarith [hp'.left,mul_le_mul_of_nonneg_right hyA (Nat.cast_nonneg b)]
  rw [← hnrm] at htiny
  obtain ⟨ρ,hρ,_,hh⟩ := normal_three hn (exp_pos _) hr hwidth hs hb0 hH hk'
    (one_le_pow₀ he') hm hp'.near (power_floor p hp'.far)
    (show exp (-y)^(E^3) ≤ exp (-4*E) by rw [← exp_nat_mul,Nat.cast_pow,exp_le_exp];linarith)
    hε (decay_exp hm' he h.low h.large (by linarith) h.margin) hu hsmall htiny
  rw [hnrm] at hh
  exact rank_log hb0 hk' hρ hh
#print axioms apply_three
end Multiplicity
