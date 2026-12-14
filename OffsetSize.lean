module

public import Offsets

@[expose] public section

namespace Multiplicity
open Filter
variable {p j b e : ℕ} [hp : Fact p.Prime] {α C : ℝ}

theorem offset_log (ha : 0 < α) (hb : b = p^j) (he : e = ⌈2*α*b⌉₊)
    (hbe : b ≤ p^e) (hbig : Real.log ((2*α+2) * Real.log p) ≤ j) :
    Real.log (Real.log (↑(p^e+b:ℕ))) ≤ (1+Real.log p) * j := by
  have h1 : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 := hp.out.pos
  have hlp := Real.log_pos h1
  have hb0 : 1 ≤ b := by rw [hb]; exact pow_pos hp0 _
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb0
  have hm : p^e+b ≤ p^(e+1) := by
    rw [pow_succ]
    have := Nat.mul_le_mul_left (p^e) hp.out.two_le
    omega
  have hm1 : (1:ℝ) < ↑(p^e+b:ℕ) := by
    have := pow_pos hp0 e
    exact_mod_cast (show 1 < p^e+b by omega)
  have hlog : Real.log (↑(p^e+b:ℕ)) ≤ ((2*α+2)*Real.log p) * b := by
    have h := Real.log_le_log (zero_lt_one.trans hm1)
      (show (↑(p^e+b:ℕ):ℝ) ≤ (p:ℝ)^(e+1) by exact_mod_cast hm)
    rw [Real.log_pow, Nat.cast_succ] at h
    have he' : (e:ℝ) < 2*α*b+1 := by
      rw [he]; exact Nat.ceil_lt_add_one (by positivity)
    apply h.trans
    rw [mul_right_comm (2*α+2)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hlp.le
  apply (Real.log_le_log (Real.log_pos hm1) hlog).trans
  rw [Real.log_mul (by positivity) (by positivity), hb, Nat.cast_pow, Real.log_pow]
  linarith

theorem offset_size (ha : 0 < α) (hcap : ∀ u : ℕ, gain p α u ≤ (u:ℝ)/4+C)
    (hb : b = p^j) (he : e = ⌈2*α*b⌉₊) (hc : 2*C ≤ b) (hl : ℕ) (hlb : hl+2 ≤ b) :
    j ≤ e ∧ 2*(b:ℝ) ≤ (e:ℝ)/α ∧ 4*(b:ℝ) ≤ ↑(p^e:ℕ) ∧
    ((e:ℝ)+j)/α + ↑(b+(hl+1)+1:ℕ) < ↑(p^e+b:ℕ) := by
  have hj : (j:ℝ)/α ≤ (b:ℝ)/4+C := by
    have H := hcap b
    rw [gain, hb, padicValNat.prime_pow] at H
    rwa [hb]
  have hE : (e:ℝ)/α ≤ ↑(p^e:ℕ)/4+C := by
    have H := hcap (p^e)
    rwa [gain, padicValNat.prime_pow] at H
  have h2 : 2*(b:ℝ) ≤ (e:ℝ)/α := by
    rw [le_div_iff₀ ha, he, mul_right_comm]
    exact Nat.le_ceil _
  have hj' : (j:ℝ) ≤ e := (div_le_div_iff_of_pos_right ha).mp
    (by linarith [Nat.cast_nonneg (α := ℝ) b] : (j:ℝ)/α ≤ (e:ℝ)/α)
  have hl' : (hl:ℝ)+2 ≤ b := by exact_mod_cast hlb
  refine ⟨by exact_mod_cast hj',h2,by linarith,?_⟩
  rw [add_div]
  simp only [Nat.cast_add, Nat.cast_one]
  linarith

end Multiplicity
