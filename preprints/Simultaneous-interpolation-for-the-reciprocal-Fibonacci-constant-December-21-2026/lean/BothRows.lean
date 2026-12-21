module

public import Adjacent
public import Clearing

@[expose] public section

/- A common multiplier for both adjacent rows, including odd h. -/
set_option autoImplicit false
open Finset MeasureScout MeasureScout.Clearing
noncomputable section
namespace FibFrame

def multiplier (n : ℕ) := factor n * Nat.fib (8*n+1)

theorem multiplier_pos (n : ℕ) : 0 < multiplier n :=
  Nat.mul_pos (factor_pos n) (Nat.fib_pos.mpr (by omega))

def numer (n i k : ℕ) := ff (14*n+i-k) * ff (7*n)
def denom (n i k : ℕ) := ff (6*n) * ff (8*n+i-k) * ff k * ff (7*n-k)

theorem floor_both {n i k d : ℕ} (hi : i ≤ 1) (hk : k ≤ 7*n) :
    6*n/d + (8*n+i-k)/d + k/d + (7*n-k)/d + (if d ≤ 8*n+i then 1 else 0) + 8*n/d ≤
      (if paid n d then 1 else 0) + (8*n+1)/d + ((14*n+i-k)/d + 7*n/d) := by
  have h1 : 6*n/d + (8*n+i-k)/d ≤ (14*n+i-k)/d := by
    rw [show 14*n+i-k = 6*n+(8*n+i-k) by omega]
    exact Nat.div_add_div_le_add_div
  have h2 := Nat.div_add_div_le_add_div (x := k) (y := 7*n-k) (z := d)
  rw [Nat.add_sub_of_le hk] at h2
  have h3 : 7*n/d + (7*n-k)/d ≤ (14*n+i-k)/d := by
    apply Nat.div_add_div_le_add_div.trans
    exact Nat.div_le_div_right (by omega)
  have h4 : k/d + (8*n+i-k)/d ≤ (8*n+1)/d := by
    apply Nat.div_add_div_le_add_div.trans
    exact Nat.div_le_div_right (by omega)
  have h5 : 8*n/d ≤ (8*n+1)/d := Nat.div_le_div_right (by omega)
  by_cases hh : paid n d
  · rw [ite_eq_left hh]
    split <;> omega
  rw [ite_eq_right hh]
  by_cases hx : d ≤ 8*n
  · unfold paid at hh
    split <;> omega
  have hy : 8*n/d = 0 := Nat.div_eq_of_lt (by omega)
  split
  · next hd =>
      have := Nat.div_pos (show d ≤ 8*n+1 by omega) (by omega : 0 < d)
      omega
  · omega

theorem clears_both {n i k : ℕ} (hi : i ≤ 1) (hk : k ≤ 7*n) :
    denom n i k * pre Nat.fib (8*n+i) ∣ multiplier n * numer n i k := by
  have hpre : pre Nat.fib (8*n+i) =
       ∏ d ∈ Ioc 0 (14*n+1), step Nat.fib d ^ (if d ≤ 8*n+i then 1 else 0 : ℕ) := by
    have he : (Ioc 0 (14*n+1)).filter (· ≤ 8*n+i) = Ioc 0 (8*n+i) := by
      ext j
      simp only [mem_filter, mem_Ioc]
      omega
    rw [← step_product, ← he, prod_filter]
    exact prod_congr rfl (fun d _ => by by_cases hh : d ≤ 8*n+i <;> simp [hh])
  have hfac : factor n =
      ∏ d ∈ Ioc 0 (14*n+1), step Nat.fib d ^ (if paid n d then 1 else 0 : ℕ) := by
    rw [prod_Ioc_succ_top (by omega : 0 ≤ 14*n),
      ite_eq_right (show ¬ paid n (14*n+1) by unfold paid; omega), pow_zero, mul_one]
    rfl
  have hK : multiplier n * ff (8*n) = factor n * ff (8*n+1) := by
    unfold multiplier ff factU
    rw [prod_range_succ, mul_assoc, mul_comm (Nat.fib (8*n+1))]
  apply Nat.dvd_of_mul_dvd_mul_right (ff_pos (8*n))
  rw [mul_right_comm (multiplier n), hK]
  unfold denom numer
  rw [hpre, hfac,
      ff_steps (m := 6*n) (N := 14*n+1) (by omega),
      ff_steps (m := 8*n+i-k) (N := 14*n+1) (by omega),
      ff_steps (m := k) (N := 14*n+1) (by omega),
      ff_steps (m := 7*n-k) (N := 14*n+1) (by omega),
      ff_steps (m := 8*n) (N := 14*n+1) (by omega),
      ff_steps (m := 8*n+1) (N := 14*n+1) (by omega),
      ff_steps (m := 14*n+i-k) (N := 14*n+1) (by omega),
      ff_steps (m := 7*n) (N := 14*n+1) (by omega)]
  simp only [← prod_mul_distrib, ← pow_add]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun _ _ => Nat.pow_dvd_pow _ (floor_both hi hk)

theorem clears_entry {n i k : ℕ} (hn : 2 ∣ n) (hi : i ≤ 1) (hk : k ≤ 7*n) :
    ∃ w : ℤ, (multiplier n:ℚ) * weight (6*n) (n/2) (n+i) k =
      (pre Nat.fib (8*n+i) : ℚ) * w := by
  obtain ⟨d,hd⟩ := clears_both hi hk
  have hsign : ∃ s : ℤ, (s : ℚ) = sign (n/2) k := by
    rcases eq_or_eq_neg_of_sq_eq_sq (a := sign (n/2) k) (b := (1:ℚ))
      (by rw [sq,sign_sq,one_pow]) with h|h
    · exact ⟨1,by simp [h]⟩
    · exact ⟨-1,by simp [h]⟩
  obtain ⟨s,hs⟩ := hsign
  have hw : weight (6*n) (n/2) (n+i) k = s * ((numer n i k : ℚ) / denom n i k) := by
    rw [weight, show 6*n+2*(n/2)=7*n by omega, show 7*n+(n+i)=8*n+i by omega,
      band, ite_eq_left hk, ← hs, rise, show 6*n+(8*n+i-k)=14*n+i-k by omega]
    simp only [facF,numer,denom,Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
    ring
  have hb : (denom n i k : ℚ) ≠ 0 := by
    unfold denom
    simp only [Nat.cast_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (fac_ne _) (fac_ne _)) (fac_ne _)) (fac_ne _)
  refine ⟨s*d,?_⟩
  rw [hw, mul_left_comm (multiplier n : ℚ), ← mul_div_assoc, ← Nat.cast_mul, hd]
  push_cast
  field_simp

theorem clears_row {n i : ℕ} (hn : 2 ∣ n) (hi : i ≤ 1) (u v : ℤ) :
    ∃ z : ℤ, (multiplier n : ℚ) * row (6*n) (n/2) (n+i) (test u v) = z := by
  rw [row, show 6*n+2*(n/2)=7*n by omega, show 7*n+(n+i)=8*n+i by omega, mul_sum]
  apply int_sum
  intro k hk
  obtain ⟨w,hw⟩ := clears_entry hn hi (Nat.le_of_lt_succ (mem_range.mp hk))
  have hs : ∃ y : ℤ, (pre Nat.fib (8*n+i) : ℚ) * partialSum (8*n+i-k) = y := by
    rw [partialSum,mul_sum]
    apply int_sum
    intro j hj
    obtain ⟨hp,hle⟩ := mem_Ioc.mp hj
    obtain ⟨z,hz⟩ := pre_dvd Nat.fib hp (show j ≤ 8*n+i by omega)
    refine ⟨z,?_⟩
    have hf := (Fpos hp).ne'
    rw [hz,Nat.cast_mul,← show F j = (Nat.fib j:ℚ) from rfl]
    push_cast
    field_simp
  obtain ⟨y,hy⟩ := hs
  refine ⟨w*((pre Nat.fib (8*n+i):ℤ)*u-v*y),?_⟩
  rw [← mul_assoc, hw, test]
  push_cast
  rw [← hy]
  ring

end FibFrame
