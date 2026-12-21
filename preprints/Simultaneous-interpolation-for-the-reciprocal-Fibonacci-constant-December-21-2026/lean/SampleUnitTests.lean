module

public import SampleResidue
public import IndexRankTest

@[expose] public section

namespace FibonacciSample
open FibonacciPrimary

theorem qpow_zero_test {p d e j : ℕ} (hd : 0 < d) (hp : p ∈ newPrimes d)
    (h5 : ¬p ∣ 5) (he0 : 0 < e) (he : e ≤ (Nat.fib d).factorization p) :
    ((1:ModGolden p e) - ↑(ratioU (ZMod (p^e))^j) = 0) ↔ d ∣ j := by
  rw [sub_eq_zero, eq_comm]
  change (↑(ratioU (ZMod (p^e))^j) : ModGolden p e) =
    ↑(1:(ModGolden p e)ˣ) ↔ _
  rw [Units.val_inj, ← orderOf_dvd_iff_pow_eq_one,
    q_order hd hp h5 he0 he]

private theorem two_ne {p e : ℕ} (he : 0 < e) (h2 : ¬p ∣ 2) :
    (2:ModGolden p e) ≠ 0 := by
  intro hz
  have hx : (2:ZMod (p^e)) = 0 := congrArg QuadraticAlgebra.re hz
  exact h2 ((dvd_pow_self p he.ne').trans ((ZMod.natCast_eq_zero_iff 2 _).mp hx))

theorem qpow_plus_zero_test {p d e j : ℕ} (hd : 0 < d) (hp : p ∈ newPrimes d)
    (h2 : ¬p ∣ 2) (h5 : ¬p ∣ 5) (he0 : 0 < e) (he : e ≤ (Nat.fib d).factorization p) :
    ((1:ModGolden p e)+↑(ratioU (ZMod (p^e))^j) = 0) ↔ d ∣ 2*j ∧ ¬d ∣ j := by
  let Q := ratioU (ZMod (p^e))
  have hprod : ((1:ModGolden p e)-↑(Q^j))*((1:ModGolden p e)+↑(Q^j)) =
      1-↑(Q^(2*j)) := by
    rw [Nat.mul_comm 2 j,pow_mul,pow_two,Units.val_mul]
    ring
  change ((1:ModGolden p e)+↑(Q^j) = 0) ↔ _
  constructor
  · intro hz
    refine ⟨(qpow_zero_test hd hp h5 he0 he).mp (by rw [← hprod,hz,mul_zero]),?_⟩
    intro h
    have hq := sub_eq_zero.mp ((qpow_zero_test hd hp h5 he0 he).mpr h)
    change (1:ModGolden p e) = ↑(Q^j) at hq
    rw [← hq,one_add_one_eq_two] at hz
    exact two_ne he0 h2 hz
  · rintro ⟨ha,hb⟩
    have hu := unit_one_sub_qpow (e:=e) hd hp h5 hb
    have hz := (qpow_zero_test hd hp h5 he0 he).mpr ha
    rw [← hprod] at hz
    exact hu.mul_right_eq_zero.mp hz

theorem unit_one_add_qpow {p d e j : ℕ} (hd : 0 < d) (hp : p ∈ newPrimes d)
    (h2 : ¬p ∣ 2) (h5 : ¬p ∣ 5) (he0 : 0 < e) (he : e ≤ (Nat.fib d).factorization p)
    (hj : d ∣ j ∨ ¬d ∣ 2*j) :
    IsUnit ((1:ModGolden p e)+↑(ratioU (ZMod (p^e))^j)) := by
  let Q := ratioU (ZMod (p^e))
  rcases hj with hj|hj
  · have hq := sub_eq_zero.mp ((qpow_zero_test hd hp h5 he0 he).mpr hj)
    rw [← hq,one_add_one_eq_two]
    exact unit_nat_mod (e:=e) (new_exponent hd hp).1 h2
  · have hprod : ((1:ModGolden p e)-↑(Q^j))*((1:ModGolden p e)+↑(Q^j)) =
        1-↑(Q^(2*j)) := by
      rw [Nat.mul_comm 2 j,pow_mul,pow_two,Units.val_mul]
      ring
    have hu := unit_one_sub_qpow (e:=e) hd hp h5 hj
    rw [← hprod] at hu
    exact isUnit_of_mul_isUnit_right hu

def evenPoint (R : Type*) [CommRing R] (m : ℕ) : (Golden R)ˣ :=
  (ratioU R)⁻¹^(m/2)

theorem evenPoint_square {R : Type*} [CommRing R] {m : ℕ} (hm : Even m) :
    evenPoint R m ^ (2:ℤ) = ratioU R ^ (-(m:ℤ)) := by
  rw [zpow_ofNat,evenPoint,←pow_mul, Nat.mul_comm (m/2),Nat.mul_div_cancel' hm.two_dvd,
    inv_pow, zpow_neg, zpow_natCast]

theorem even_sample_rank {p d e m : ℕ} (hd : 0 < d) (hp : p ∈ newPrimes d)
    (h5 : ¬p ∣ 5) (he0 : 0 < e) (he : e ≤ (Nat.fib d).factorization p) (hm : Even m)
    (δ : (ModGolden p e)ˣ) (i j : ℤ) :
    FibFrame.indexFibUnit (alphaU (ZMod (p^e))) (betaU (ZMod (p^e))) δ
      (evenPoint (ZMod (p^e)) m) i j = 0 ↔ (d:ℤ) ∣ i*(m:ℤ)+j := by
  let Q := ratioU (ZMod (p^e))
  have hq : alphaU (ZMod (p^e))/betaU (ZMod (p^e)) = Q ^ (-1:ℤ) := by
    simp [Q,ratioU,inv_div]
  rw [FibFrame.indexFibUnit_eq_zero_iff, evenPoint_square hm,hq,
    ← zpow_mul, ← zpow_mul, ← zpow_add, ← orderOf_dvd_iff_zpow_eq_one,
    q_order hd hp h5 he0 he, show (-1:ℤ)*j + (-m:ℤ)*i = -(i*m+j) by ring,dvd_neg]

end FibonacciSample
