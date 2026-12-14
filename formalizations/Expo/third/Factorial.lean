module

public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

/-!
# The factorial norm at the exponential radius

The normalization `ρ ^ (p - 1) = ‖(p : K)‖` and `0 < ρ < 1` suffice. Bézout's
identity determines the norm of the prime-to-`p` part of each integer, and
Legendre's formula then expresses the factorial norm through the digit sum.
-/

namespace Expo.Factorial

open IsUltrametricDist

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]
  {p : ℕ} {ρ : ℝ}

/-- Reduction of a natural number is zero precisely for multiples of `p`. -/
theorem norm_nat_lt_one_iff (hp : p.Prime) (hr : 0 < ρ) (hr1 : ρ < 1)
    (hrad : ρ ^ (p - 1) = ‖(p : K)‖) (j : ℕ) :
    ‖(j : K)‖ < 1 ↔ p ∣ j := by
  have hpK : ‖(p : K)‖ < 1 := by
    rw [← hrad]
    exact pow_lt_one₀ hr.le hr1 (Nat.sub_pos_of_lt hp.one_lt).ne'
  constructor
  · intro hj
    by_contra hn
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr hn)
    have hbez : (a : K) * p + (b : K) * j = 1 := by exact_mod_cast hab
    have hmul (z : ℤ) {x : K} (hx : ‖x‖ < 1) : ‖(z : K) * x‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg x) (norm_intCast_le_one K z)).trans_lt hx
    have hlt := (norm_add_le_max ((a : K) * p) ((b : K) * j)).trans_lt
      (max_lt (hmul a hpK) (hmul b hj))
    rw [hbez, norm_one] at hlt
    exact lt_irrefl _ hlt
  · rintro ⟨m, rfl⟩
    rw [Nat.cast_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one K m)).trans_lt hpK

/-- The factor coprime to `p` has norm one. -/
theorem norm_nat (hp : p.Prime) (hr : 0 < ρ) (hr1 : ρ < 1)
    (hrad : ρ ^ (p - 1) = ‖(p : K)‖) {j : ℕ} (hj : j ≠ 0) :
    ‖(j : K)‖ = ‖(p : K)‖ ^ j.factorization p := by
  have hu : ‖(↑(ordCompl[p] j) : K)‖ = 1 := by
    refine le_antisymm (norm_natCast_le_one K _) (not_lt.mp ?_)
    rw [norm_nat_lt_one_iff hp hr hr1 hrad]
    exact Nat.not_dvd_ordCompl hp hj
  calc
    _ = ‖((ordProj[p] j * ordCompl[p] j : ℕ) : K)‖ := by
      rw [Nat.ordProj_mul_ordCompl_eq_self]
    _ = _ := by rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, hu, mul_one]

/-- Legendre's formula in the normalization determined by `ρ`. -/
theorem norm_factorial (hp : p.Prime) (hr : 0 < ρ) (hr1 : ρ < 1)
    (hrad : ρ ^ (p - 1) = ‖(p : K)‖) (j : ℕ) :
    ‖(j.factorial : K)‖ = ρ ^ (j - (Nat.digits p j).sum) := by
  rw [norm_nat hp hr hr1 hrad j.factorial_ne_zero, ← hrad, ← pow_mul,
    Nat.sub_one_mul_factorization_factorial hp]

/-- At the boundary radius, the size of a Taylor term is its derivative
norm times `ρ` raised to the digit sum of its index. -/
theorem norm_div (hp : p.Prime) (hr : 0 < ρ) (hr1 : ρ < 1)
    (hrad : ρ ^ (p - 1) = ‖(p : K)‖) (x : K) (j : ℕ) :
    ‖x / (j.factorial : K)‖ * ρ ^ j = ρ ^ (Nat.digits p j).sum * ‖x‖ := by
  have hn : ‖(j.factorial : K)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr j.factorial_ne_zero)
  have heq : ρ ^ j = ‖(j.factorial : K)‖ * ρ ^ (Nat.digits p j).sum := by
    rw [norm_factorial hp hr hr1 hrad, ← pow_add, Nat.sub_add_cancel (Nat.digit_sum_le p j)]
  rw [_root_.norm_div, heq, ← mul_assoc, div_mul_cancel₀ _ hn, mul_comm]

end Expo.Factorial
