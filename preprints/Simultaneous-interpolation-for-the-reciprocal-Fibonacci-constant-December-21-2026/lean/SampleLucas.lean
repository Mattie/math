module

public import SampleMultiplier

@[expose] public section

namespace FibonacciSample
open FibonacciPrimary

def lucasNat (n : ℕ) : ℕ := Nat.fib (n+1)+Nat.fib (n-1)

theorem lucasNat_pos {j : ℕ} : 0 < lucasNat j := by
  unfold lucasNat
  exact Nat.add_pos_left (Nat.fib_pos.mpr (Nat.succ_pos j)) _

theorem fib_double_nat {j : ℕ} (hj : 0 < j) :
    Nat.fib (2*j) = Nat.fib j * lucasNat j := by
  rw [Nat.fib_two_mul, lucasNat]
  congr 1
  have h := Nat.fib_add_one hj.ne'
  omega

theorem lucas_exponent_in_window {p d B j : ℕ} (hd : 0 < d) (hp : p ∈ newPrimes d)
    (hB : B < p) (hj : 2*j ≤ B*d) (hj0 : 0 < j) :
    (lucasNat j).factorization p =
      if d ∣ 2*j ∧ ¬d ∣ j then rankExponent p d else 0 := by
  have h2 := fib_exponent_in_window hd hp hB hj (by omega : 0 < 2*j)
  rw [fib_double_nat hj0, Nat.factorization_mul (Nat.fib_pos.mpr hj0).ne'
    lucasNat_pos.ne',add_apply,fib_exponent_in_window hd hp hB (by omega : j ≤ B*d) hj0] at h2
  by_cases h : d ∣ j
  · have h' : d ∣ 2*j := dvd_mul_of_dvd_right h 2
    simp [h,h'] at h2 ⊢
    omega
  · by_cases h' : d ∣ 2*j
    · simpa [h,h'] using h2
    · simpa [h,h'] using h2

end FibonacciSample
