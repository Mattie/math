module

public import SampleResidue
public import BothRows
public import PrimaryQuotient

@[expose] public section

namespace FibonacciSample
open Finset MeasureScout MeasureScout.Clearing FibonacciPrimary

def rankExponent (p d : ℕ) : ℕ := (Nat.fib d).factorization p

theorem fib_exponent_in_window {p d B j : ℕ} (hd : 0 < d) (hp : p ∈ newPrimes d)
    (hB : B < p) (hj : j ≤ B*d) (hj0 : 0 < j) :
    (Nat.fib j).factorization p = if d ∣ j then rankExponent p d else 0 := by
  by_cases h : d ∣ j
  · rw [ite_eq_left h]
    obtain ⟨m,hm⟩ := h
    have hpos : 0 < m := Nat.pos_of_ne_zero fun hm0 => by simp [hm0] at hm; omega
    have hle : m ≤ B := by
      apply Nat.le_of_mul_le_mul_left _ hd
      simpa only [← hm,Nat.mul_comm d B] using hj
    have hnd : ¬p ∣ m := fun hp' => (not_le_of_gt hB) ((Nat.le_of_dvd hpos hp').trans hle)
    obtain ⟨hp',hpd,_,_⟩ := new_exponent hd hp
    rw [hm,Nat.mul_comm]
    exact fib_factorization_mul_index hp' hd hpos hpd hnd
  · rw [ite_eq_right h]
    exact Nat.factorization_eq_zero_of_not_dvd (mt (prime_fib_rank hd hp j).mp h)

theorem step_exponent_in_window {p d B j : ℕ} (hd : 0 < d) (hp : p ∈ newPrimes d)
    (hB : B < p) (hj : j ≤ B*d) (hj0 : 0 < j) :
    (step Nat.fib j).factorization p = if j = d then rankExponent p d else 0 := by
  by_cases h : j = d
  · subst j
    rw [ite_eq_left rfl]
    exact (new_exponent hd hp).2.2.2
  · rw [ite_eq_right h,step_factorization hj0, fib_exponent_in_window hd hp hB hj hj0]
    split_ifs with hdiv
    · have hlt : d < j := (Nat.le_of_dvd hj0 hdiv).lt_of_ne (Ne.symm h)
      have hp0 := pre_pos (fun _ hx => Nat.fib_pos.mpr hx) (j-1)
      have hpre := pre_dvd Nat.fib hd (show d ≤ j-1 by omega)
      have hle := (Nat.factorization_le_iff_dvd (Nat.fib_pos.mpr hd).ne' hp0.ne').mpr hpre p
      exact Nat.sub_eq_zero_of_le hle
    · exact Nat.zero_sub _

theorem factor_exponent {p d B m : ℕ} (hd : 0 < d) (hp : p ∈ newPrimes d)
    (hB : B < p) (hm : 14*m ≤ B*d) :
    (factor m).factorization p = if paid m d then rankExponent p d else 0 := by
  unfold factor
  rw [Nat.factorization_prod (fun j hj => pow_ne_zero _ (Density.step_pos (mem_Ioc.mp hj).1).ne')]
  have he :
      (∑ j ∈ Ioc 0 (14*m),
        ((step Nat.fib j)^(if paid m j then 1 else 0 : ℕ)).factorization) p =
      ∑ j ∈ Ioc 0 (14*m), ((step Nat.fib j)^(if paid m j then 1 else 0 : ℕ)).factorization p := by
    induction (Ioc 0 (14*m)) using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => rw [sum_insert hj,sum_insert hj,add_apply,ih]
  rw [he]
  by_cases hpaid : paid m d
  · have hmem : d ∈ Ioc 0 (14*m) := mem_Ioc.mpr ⟨hd,by have := hpaid.1; omega⟩
    rw [ite_eq_left hpaid, sum_eq_single_of_mem d hmem]
    · rw [ite_eq_left hpaid, pow_one]
      exact (new_exponent hd hp).2.2.2
    · intro j hj hne
      rw [Nat.factorization_pow]
      simp only [smul_apply]
      rw [step_exponent_in_window hd hp hB ((mem_Ioc.mp hj).2.trans hm) (mem_Ioc.mp hj).1,
        ite_eq_right hne, smul_zero]
  · rw [ite_eq_right hpaid]
    apply sum_eq_zero
    intro j hj
    by_cases heq : j = d
    · subst j
      simp [hpaid]
    · rw [Nat.factorization_pow]
      simp only [smul_apply]
      rw [step_exponent_in_window hd hp hB ((mem_Ioc.mp hj).2.trans hm) (mem_Ioc.mp hj).1,
        ite_eq_right heq, smul_zero]

theorem multiplier_exponent {p d B m : ℕ} (hd : 0 < d) (hp : p ∈ newPrimes d)
    (hB : B < p) (hm : 14*m+1 ≤ B*d) :
    (FibFrame.multiplier m).factorization p =
      (if paid m d then rankExponent p d else 0) +
      (if d ∣ 8*m+1 then rankExponent p d else 0) := by
  unfold FibFrame.multiplier
  rw [Nat.factorization_mul (factor_pos m).ne' (Nat.fib_pos.mpr (by omega)).ne',
      add_apply,
      factor_exponent hd hp hB (by omega),
      fib_exponent_in_window hd hp hB (show 8*m+1 ≤ B*d by omega) (by omega)]

end FibonacciSample
