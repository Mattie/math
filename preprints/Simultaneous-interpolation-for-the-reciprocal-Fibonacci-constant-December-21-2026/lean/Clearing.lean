module

public import Density

/- The multiplier uses only the increments that survive in the (6,7,8) sieve. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Finset Filter Topology
namespace MeasureScout.Clearing

open Density

def paid (n d : ℕ) : Prop := d ≤ 8*n ∧ 7*n/d + 7*n/d ≤ 6*n/d + 8*n/d

instance (n d : ℕ) : Decidable (paid n d) := by unfold paid; infer_instance

def factor (n : ℕ) := ∏ d ∈ Ioc 0 (14*n), (step Nat.fib d) ^ (if paid n d then 1 else 0 : ℕ)

def mult (n : ℕ) : ℚ := factor n

lemma factor_pos (n : ℕ) : 0 < factor n := by
  exact prod_pos (fun _ hd => pow_pos (Density.step_pos (mem_Ioc.mp hd).1) _)

lemma mult_pos (n : ℕ) : 0 < mult n := by
  unfold mult
  exact_mod_cast factor_pos n

lemma log_mult (n : ℕ) :
    lg (mult n) = ∑ d ∈ Ioc 0 (14*n), if paid n d then atom d else 0 := by
  unfold mult factor atom lg
  push_cast
  rw [Real.log_prod, sum_div]
  · refine sum_congr rfl fun d _ => ?_
    by_cases h : paid n d <;> simp [h]
  · intro d hd
    exact pow_ne_zero _ (by exact_mod_cast (Density.step_pos (mem_Ioc.mp hd).1).ne')

lemma covers_weight {n k d : ℕ} (hk : k ≤ 7*n) (_hd : 0 < d) (hd' : d ≤ 8*n) :
    6*n/d + (8*n-k)/d + k/d + (7*n-k)/d + 1 ≤
    (if paid n d then 1 else 0) + ((14*n-k)/d + 7*n/d) := by
  have x : 7*n/d + (7*n-k)/d ≤ (14*n-k)/d := by
    rw [show 14*n-k = 7*n+(7*n-k) by omega]
    exact Nat.div_add_div_le_add_div
  have y := Nat.div_add_div_le_add_div (x := k) (y := 8*n-k) (z := d)
  rw [Nat.add_sub_of_le (show k ≤ 8*n by omega)] at y
  have a : 6*n/d + (8*n-k)/d ≤ (14*n-k)/d := by
    rw [show 14*n-k = 6*n+(8*n-k) by omega]
    exact Nat.div_add_div_le_add_div
  have b := Nat.div_add_div_le_add_div (x := k) (y := 7*n-k) (z := d)
  rw [Nat.add_sub_of_le hk] at b
  by_cases hh : paid n d
  · rw [ite_eq_left hh]; omega
  · rw [ite_eq_right hh]
    unfold paid at hh
    omega

theorem clears {n k : ℕ} (hk : k ≤ 7*n) :
    bot n k * pre Nat.fib (8*n) ∣ factor n * top n k := by
  have hpre : pre Nat.fib (8*n) =
       ∏ d ∈ Ioc 0 (14*n), step Nat.fib d ^ (if d ≤ 8*n then 1 else 0 : ℕ) := by
    have he : (Ioc 0 (14*n)).filter (· ≤ 8*n) = Ioc 0 (8*n) := by
      ext i
      simp only [mem_filter, mem_Ioc]
      omega
    rw [← step_product, ← he, prod_filter]
    exact prod_congr rfl (fun d _ => by by_cases hh : d ≤ 8*n <;> simp [hh])
  unfold bot top factor
  rw [hpre,
      ff_steps (m := 6*n) (N := 14*n) (by omega),
      ff_steps (m := 8*n-k) (N := 14*n) (by omega),
      ff_steps (m := k) (N := 14*n) (by omega),
      ff_steps (m := 7*n-k) (N := 14*n) (by omega),
      ff_steps (m := 14*n-k) (N := 14*n) (by omega),
      ff_steps (m := 7*n) (N := 14*n) (by omega)]
  simp only [← prod_mul_distrib, ← pow_add]
  refine Finset.prod_dvd_prod_of_dvd _ _ ?_
  intro d hd
  have hd0 := (mem_Ioc.mp hd).1
  apply Nat.pow_dvd_pow
  by_cases H : d ≤ 8*n
  · rw [ite_eq_left H]
    exact covers_weight hk hd0 H
  · rw [ite_eq_right H, Nat.div_eq_of_lt (show 6*n < d by omega),
      Nat.div_eq_of_lt (show 8*n-k < d by omega), Nat.div_eq_of_lt (show k < d by omega),
      Nat.div_eq_of_lt (show 7*n-k < d by omega)]
    exact Nat.zero_le _

theorem weighted {n k : ℕ} (hk : k ≤ 7*n) :
    ∃ w : ℤ, mult n * weight n k = (pre Nat.fib (8*n) : ℚ) * w := by
  obtain ⟨d,he⟩ := clears hk
  have hd : |mult n * weight n k| = (pre Nat.fib (8*n) : ℚ) * d := by
    rw [abs_mul, abs_of_pos (mult_pos _), weight_abs hk, mult, ← mul_div_assoc, ← Nat.cast_mul, he]
    have hb : (bot n k : ℚ) ≠ 0 := by exact_mod_cast (bot_pos _ _).ne'
    simp only [Nat.cast_mul]
    field_simp
  rcases le_total 0 (mult n * weight n k) with hx|hx
  · exact ⟨d,by simpa [abs_of_nonneg hx] using hd⟩
  · refine ⟨-(d:ℤ), ?_⟩
    rw [abs_of_nonpos hx] at hd
    push_cast
    rw [mul_neg, ← hd, neg_neg]

theorem integer (n : ℕ) :
    ∃ A B : ℤ, mult n * coeff n = A ∧ mult n * finitePart n = B := by
  unfold coeff finitePart
  rw [mul_sum, mul_sum]
  have hA : ∃ A : ℤ, ∑ k ∈ range (7*n+1), mult n * weight n k = A := by
    apply int_sum
    intro k hk
    obtain ⟨w,hw⟩ := weighted (Nat.le_of_lt_succ (mem_range.mp hk))
    exact ⟨(pre Nat.fib (8*n) : ℤ) * w, by push_cast; exact hw⟩
  obtain ⟨A,hA⟩ := hA
  refine ⟨A,?_⟩
  simp only [hA,true_and]
  apply int_sum
  intro k hk
  obtain ⟨w,hw⟩ := weighted (Nat.le_of_lt_succ (mem_range.mp hk))
  rw [← mul_assoc, hw, mul_sum]
  apply int_sum
  intro j hj
  obtain ⟨hp,hle⟩ := mem_Ioc.mp hj
  obtain ⟨z,hz⟩ := pre_dvd Nat.fib hp (show j ≤ 8*n by omega)
  refine ⟨(z:ℤ)*w,?_⟩
  have hi := (Fpos hp).ne'
  rw [hz, Nat.cast_mul, ← show F j = (Nat.fib j : ℚ) from rfl]
  push_cast
  field_simp


end MeasureScout.Clearing
