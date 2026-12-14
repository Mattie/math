module

public import SlopeThree
public import Parameters

@[expose] public section

namespace Multiplicity
open Real
variable {p H k e b E : ℕ} [hp : Fact p.Prime] {y A L V : ℝ}

theorem tiny_bound (hb : 0 < b) (ha : 0 < A) (hL : 1 ≤ L)
    (hy : (A-y)*b ≤ 1/A)
    (hv : V ≤ 2*A*b + log p)
    (ht : 2*log L + 2*log b + 6 + log p + 3/A < A*b) :
    L*exp (-y)^b < 1 ∧
    L*exp (-y)^b*exp 1*widthCost b*(exp 1*(L*(exp (-y)^b)^2)) < exp (-V) := by
  have hl0 := zero_lt_one.trans_le hL
  have hw := zero_lt_one.trans_le (width_one hb)
  have hl := log_nonneg hL
  have h1 := log_nonneg (by exact_mod_cast hb : (1:ℝ) ≤ b)
  have hx := log_prime p
  have h3 : 3/A = 3*(1/A) := by ring
  constructor
  · rw [← log_lt_log_iff (by positivity) one_pos,log_one,log_mul hl0.ne' (by positivity),
      log_pow,log_exp]
    linarith [show 0 < 1/A by positivity]
  rw [← log_lt_log_iff (by positivity) (exp_pos _),log_exp,log_mul (by positivity) (by positivity),
    log_mul (by positivity) hw.ne',log_mul (by positivity) (by positivity),log_mul hl0.ne' (by positivity),
    log_pow,log_exp,log_exp,log_mul (by positivity) (by positivity),log_exp,
    log_mul hl0.ne' (by positivity),log_pow,log_pow,log_exp]
  push_cast
  linarith [log_width hb]

theorem power_floor (p : ℕ) [hp : Fact p.Prime] {D : ℕ} (h : b+D < p^e) :
    FloorNorm p (p^e+b) D ‖((p^e:ℕ):PadicComplex p)‖ := by
  intro t ht ht'
  have ht0 : 0 < t := by omega
  have he : padicValNat p t ≤ e := by
    by_contra! hn
    have h1 := Nat.le_of_dvd ht0 ((pow_dvd_pow p hn : p^(e+1) ∣ p^padicValNat p t).trans
      (pow_padicValNat_dvd (p := p) (n := t)))
    rw [pow_succ] at h1
    have h2 := Nat.mul_le_mul_left (p^e) hp.out.two_le
    omega
  rw [norm_exp p _ (pow_pos hp.out.pos e),norm_exp p t ht0,padicValNat.prime_pow,exp_le_exp]
  exact mul_le_mul_of_nonneg_right (neg_le_neg (by exact_mod_cast he)) (log_prime p).le

omit hp in
theorem short_error {n : ℕ} (he : 1 ≤ (E:ℝ)) (hb : 0 < b) (hb' : b ≤ 4*E^3)
    (hs : (16*logLoss n + 48)*log E < E)
    (hbig : 8*(12 + log p + 3/A) ≤ E)
    (hu : (E:ℝ) ≤ 4*A*b)
    (hl : log L ≤ logLoss n * log E) :
    2*log L + 2*log b + 6 + log p + 3/A < A*b := by
  have h0 := zero_lt_one.trans_le he
  have h := log_le_log (by positivity : (0:ℝ) < b)
    (by exact_mod_cast hb' : (b:ℝ) ≤ 4*(E:ℝ)^3)
  rw [log_mul (by norm_num) (by positivity),log_pow] at h
  push_cast at h
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
end Multiplicity
