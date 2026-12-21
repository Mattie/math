module

public import Density
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace FibonacciPrimary
open Nat

def fibQuot (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => fibQuot d m * fib d + fib (m*(d+1)+1)

theorem fibQuot_mul (d m : ℕ) : fibQuot d m * fib (d+1) = fib (m*(d+1)) := by
  induction m with
  | zero => simp [fibQuot]
  | succ m ih =>
    rw [fibQuot, add_mul, mul_right_comm (fibQuot d m), ih]
    simpa only [Nat.succ_mul, Nat.add_assoc] using (fib_add (m*(d+1)) d).symm

theorem fibQuot_cast (p d : ℕ) (h : p ∣ fib (d+1)) (m : ℕ) :
    ((fib (m*(d+1)+1) : ℕ) : ZMod p) = (fib (d+2):ZMod p)^m ∧
    (fibQuot d m : ZMod p)*(fib (d+2):ZMod p) = (m:ZMod p)*(fib (d+2):ZMod p)^m := by
  have hz : (fib (d+1):ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  have he : (fib d : ZMod p) = (fib (d+2):ZMod p) := by
    rw [Nat.fib_add_two, Nat.cast_add, hz, add_zero]
  induction m with
  | zero => simp [fibQuot]
  | succ m ih =>
    have hm : (fib (m*(d+1)):ZMod p) = 0 := by
      rw [← fibQuot_mul, Nat.cast_mul, hz, mul_zero]
    constructor
    · rw [Nat.succ_mul, Nat.fib_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hm, zero_mul,
        zero_add, ih.1, pow_succ]
    · rw [fibQuot, Nat.cast_add, Nat.cast_mul, he, ih.1, Nat.cast_succ, pow_succ]
      linear_combination (fib (d+2):ZMod p) * ih.2

theorem fib_factorization_mul_index {p d m : ℕ} (hp : p.Prime) (hd : 0 < d) (hm : 0 < m)
    (hpd : p ∣ fib d) (hpm : ¬ p ∣ m) :
    (fib (m*d)).factorization p = (fib d).factorization p := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let _ : Fact p.Prime := ⟨hp⟩
  have hn : fib (m*(d+1)) ≠ 0 := (fib_pos.mpr (Nat.mul_pos hm (Nat.succ_pos _))).ne'
  have hq : fibQuot d m ≠ 0 :=
    left_ne_zero_of_mul (by rwa [fibQuot_mul])
  have hbase : (fib (d+2):ZMod p) ≠ 0 := by
    intro hz
    have hpd' := (ZMod.natCast_eq_zero_iff _ _).mp hz
    have h₁ := Nat.dvd_gcd hpd hpd'
    rw [(fib_coprime_fib_succ (d+1)).gcd_eq_one] at h₁
    exact hp.ne_one (Nat.dvd_one.mp h₁)
  have hquot : ¬ p ∣ fibQuot d m := by
    intro h
    have hh := (fibQuot_cast p d hpd m).2
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr h, zero_mul] at hh
    exact mul_ne_zero (fun hz => hpm ((ZMod.natCast_eq_zero_iff _ _).mp hz))
      (pow_ne_zero _ hbase) hh.symm
  rw [← fibQuot_mul, factorization_mul hq (fib_pos.mpr (Nat.succ_pos _)).ne']
  simp [factorization_eq_zero_of_not_dvd hquot]

end FibonacciPrimary
