module

public import SmallError
public import Endpoints

@[expose] public section

namespace Multiplicity
open Real Filter
variable {p e j b E : ℕ} [hp : Fact p.Prime] {A α : ℝ}

structure Prepared (p b e E : ℕ) (A : ℝ) : Prop where
  ok : Ready 1 (p^e+b) E A
  hb : 0 < b
  large : 4/A ≤ b
  near : b ≤ 4*E^3
  far : b+4*E^3 < p^e
  left : 2*A*b ≤ (e:ℝ)*log p
  right : (e:ℝ)*log p ≤ 2*A*b + log p
  lb : 2*A*b ≤ E
  ub : (E:ℝ) ≤ 4*A*b
  small : (16*logLoss 1 + 48)*log E < E
  big : 8*(12 + log p + 3/A) ≤ E

theorem bound_b (ha : 0 < A) (he : 1 ≤ (E:ℝ)) (hs : 8/A ≤ E)
    (hl : 2*A*b ≤ E) : b ≤ 4*E^3 := by
  have h1 := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg E : (0:ℝ) ≤ _)
  have h2 : (b:ℝ) ≤ 1/(2*A)*E := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)];linarith
  have h3 : 1/(2*A) ≤ 8/A := by field_simp;norm_num
  have h4 : (E:ℝ)^2 ≤ (E:ℝ)^3 := pow_le_pow_right₀ he (by decide)
  have h5 := h2.trans ((mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg E)).trans h1)
  exact_mod_cast (show (b:ℝ) ≤ 4*(E:ℝ)^3 by nlinarith)

theorem prepare_seq (ha : 0 < A) (ha' : A = log p * α) (hα : 0 < α)
    (hb : 0 < b) (he : e = ⌈2*α*b⌉₊) (hb' : 4/A ≤ b)
    (hc : log p + 2 ≤ 2*A*b)
    (hE : E = size (p^e+b)) (h : Ready 1 (p^e+b) E A)
    (hbig : 8*(12 + log p + 3/A) ≤ E)
    (hsm : (16*logLoss 1 + 48)*log E < E)
    (hcube : 16*E^3 < p^e+b) : Prepared p b e E A := by
  have hl := log_prime p
  have h0 : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  have h1 : 2*α*b ≤ (e:ℝ) := by rw [he];exact Nat.le_ceil _
  have h2 : (e:ℝ) < 2*α*b+1 := by rw [he];exact Nat.ceil_lt_add_one (by positivity)
  have hx : 2*A*b ≤ (e:ℝ)*log p := by
    rw [ha'];linarith only [mul_le_mul_of_nonneg_right h1 hl.le]
  have hy : (e:ℝ)*log p ≤ 2*A*b + log p := by
    rw [ha'];linarith only [mul_le_mul_of_nonneg_right h2.le hl.le]
  have he0 : 0 < p^e := pow_pos hp.out.pos _
  have hl' := log_le_log (by positivity : (0:ℝ) < (p:ℝ)^e)
    (by exact_mod_cast (Nat.le_add_right (p^e) b) : (p:ℝ)^e ≤ ↑(p^e+b:ℕ))
  rw [log_pow] at hl'
  have hlow := hx.trans (hl'.trans h.low)
  have hnear := bound_b ha h.one h.slope hlow
  have hfar : b+4*E^3 < p^e := by omega
  refine ⟨h,hb,hb',hnear,hfar,hx,hy,hlow,?_,hsm,hbig⟩
  have hp' := log_le_log (by positivity : (0:ℝ) < ↑(p^e+b:ℕ))
    (by exact_mod_cast (show p^e+b ≤ 2*p^e by omega) : (↑(p^e+b:ℕ):ℝ) ≤ 2*(p:ℝ)^e)
  rw [log_mul (by norm_num) (by positivity),log_pow] at hp'
  have he' : (E:ℝ) < log (↑(p^e+b:ℕ):ℝ)+1 := by
    rw [hE,size]
    exact Nat.ceil_lt_add_one (log_nonneg (by exact_mod_cast (show 1 ≤ p^e+b by omega)))
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
end Multiplicity
