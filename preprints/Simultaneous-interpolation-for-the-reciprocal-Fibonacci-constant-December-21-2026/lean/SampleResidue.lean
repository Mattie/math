module

public import PrimaryRank
public import Packed
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Group

@[expose] public section

namespace FibonacciSample
open FibonacciPrimary

theorem prime_fib_rank {p d : ℕ} (hd : 0 < d) (hp : p ∈ newPrimes d) (n : ℕ) :
    p ∣ Nat.fib n ↔ d ∣ n := by
  obtain ⟨_,hpd,hmin⟩ := (mem_newPrimes_iff hd).mp hp
  constructor
  · intro hpn
    let k := Nat.gcd d n
    have hkp : 0 < k := Nat.gcd_pos_of_pos_left _ hd
    have hkd : k ≤ d := Nat.gcd_le_left _ hd
    have hk : p ∣ Nat.fib k := by
      unfold k
      rw [Nat.fib_gcd]
      exact Nat.dvd_gcd hpd hpn
    have he : k = d := hkd.eq_or_lt.resolve_right (fun h => hmin k hkp h hk)
    exact he ▸ Nat.gcd_dvd_right d n
  · intro h
    exact hpd.trans (Nat.isDvdSequence_fib d n h)

section Ring
variable (R : Type*) [CommRing R]
abbrev Golden := QuadraticAlgebra R 1 1

def alpha : Golden R := ⟨0,1⟩
def beta : Golden R := 1-alpha R
def delta : Golden R := alpha R-beta R

theorem alpha_sq : alpha R^2 = alpha R+1 := by
  ext <;> simp [alpha, pow_two] <;> rfl

theorem beta_sq : beta R^2 = beta R+1 := by
  unfold beta
  linear_combination alpha_sq R

theorem pair_mul : alpha R * beta R = -1 := by
  unfold beta
  linear_combination -(alpha_sq R)

theorem delta_sq : delta R^2 = 5 := by
  unfold delta beta
  linear_combination 4*(alpha_sq R)

def alphaU : (Golden R)ˣ where
  val := alpha R
  inv := -beta R
  val_inv := by rw [mul_neg,pair_mul,neg_neg]
  inv_val := by rw [mul_comm,mul_neg,pair_mul,neg_neg]

def betaU : (Golden R)ˣ where
  val := beta R
  inv := -alpha R
  val_inv := by rw [mul_neg,mul_comm (beta R),pair_mul,neg_neg]
  inv_val := by rw [neg_mul,pair_mul,neg_neg]

def ratioU : (Golden R)ˣ := betaU R / alphaU R

theorem ratioU_pow_sub (n : ℕ) :
    (↑(alphaU R ^ n) : Golden R)*((1:Golden R)-↑(ratioU R ^ n)) =
      (Nat.fib n:Golden R)*delta R := by
  have h : (Nat.fib n:Golden R)*delta R = (alpha R)^n-(beta R)^n := by
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => simp [delta]
    | more n ih₀ ih₁ =>
      rw [Nat.fib_add_two, Nat.cast_add, add_mul, ih₀, ih₁,
        pow_add (alpha R) n 2, pow_add (beta R) n 2,
        alpha_sq, beta_sq, pow_succ, pow_succ]
      ring
  have hc : alphaU R^n * ratioU R^n = betaU R^n := by
    rw [← mul_pow, ratioU]
    congr 1
    simp [div_eq_mul_inv, mul_comm (alphaU R), mul_assoc]
  rw [h,mul_sub,mul_one,← Units.val_mul,hc]
  rfl

end Ring

abbrev ModGolden (p e : ℕ) := Golden (ZMod (p^e))

def reduce (p e : ℕ) : FibFrame.Packed.O →+* ModGolden p e where
  toFun x := ⟨x.re, x.im⟩
  map_zero' := by ext <;> simp
  map_one' := by
    apply QuadraticAlgebra.ext
    · change ((1:ℤ):ZMod (p^e)) = 1
      exact Int.cast_one
    · change ((0:ℤ):ZMod (p^e)) = 0
      exact Int.cast_zero
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

theorem reduce_zero_iff {p e : ℕ} (x : FibFrame.Packed.O) :
    reduce p e x = 0 ↔ (p^e : FibFrame.Packed.O) ∣ x := by
  have hr : (reduce p e x).re = (x.re:ZMod (p^e)) := rfl
  have hi : (reduce p e x).im = (x.im:ZMod (p^e)) := rfl
  rw [QuadraticAlgebra.ext_iff,hr,hi]
  simp only [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa only [map_natCast, map_pow, Nat.cast_pow] using
    (QuadraticAlgebra.algebraMap_dvd_iff (a:=(1:ℤ)) (b:=(1:ℤ))
      (r:=((p^e:ℕ):ℤ)) (z:=x)).symm

theorem unit_nat_mod {p e n : ℕ} (hp : p.Prime) (h : ¬p ∣ n) :
    IsUnit (n : ModGolden p e) := by
  have hc : n.Coprime p := (hp.coprime_iff_not_dvd.mpr h).symm
  have hz : IsUnit (n : ZMod (p^e)) := ⟨ZMod.unitOfCoprime _ (hc.pow_right _),rfl⟩
  simpa using hz.map (algebraMap (ZMod (p^e)) (ModGolden p e))

theorem delta_unit_mod {p e : ℕ} (hp : p.Prime) (h5 : ¬p ∣ 5) :
    IsUnit (delta (ZMod (p^e))) := by
  have hu : IsUnit (delta (ZMod (p^e))^2) := by rw [delta_sq]; exact unit_nat_mod (e:=e) hp h5
  rw [pow_two] at hu
  exact isUnit_of_mul_isUnit_right hu

theorem qpow_eq_one_iff {p e n : ℕ} (hp : p.Prime) (h5 : ¬p ∣ 5) :
    ratioU (ZMod (p^e))^n = 1 ↔ p^e ∣ Nat.fib n := by
  let R := ZMod (p^e)
  have hδ := delta_unit_mod (e:=e) hp h5
  have ha := (alphaU R^n).isUnit
  have h := ratioU_pow_sub R n
  have hc : (Nat.fib n:ModGolden p e)=0 ↔ p^e ∣ Nat.fib n := by
    constructor
    · intro hz
      exact (ZMod.natCast_eq_zero_iff _ _).mp (congrArg QuadraticAlgebra.re hz)
    · intro hz
      ext <;> simp [(ZMod.natCast_eq_zero_iff _ _).mpr hz]
  constructor
  · intro he
    rw [he,Units.val_one,sub_self,mul_zero] at h
    apply hc.mp
    exact (hδ.mul_left_eq_zero.mp h.symm)
  · intro hn
    rw [hc.mpr hn,zero_mul] at h
    have he := sub_eq_zero.mp (ha.mul_right_eq_zero.mp h)
    exact Units.val_inj.mp he.symm

theorem q_order {p d e : ℕ} (hd : 0 < d) (hp : p ∈ newPrimes d)
    (h5 : ¬p ∣ 5) (he0 : 0 < e) (he : e ≤ (Nat.fib d).factorization p) :
    orderOf (ratioU (ZMod (p^e))) = d := by
  have hp' := (new_exponent hd hp).1
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    exact (qpow_eq_one_iff hp' h5).mpr
      ((hp'.pow_dvd_iff_le_factorization (Nat.fib_pos.mpr hd).ne').mpr he)
  · apply (prime_fib_rank hd hp _).mp
    exact (dvd_pow_self p he0.ne').trans ((qpow_eq_one_iff hp' h5).mp (pow_orderOf_eq_one _))

theorem unit_one_sub_qpow {p d e j : ℕ} (hd : 0 < d) (hp : p ∈ newPrimes d)
    (h5 : ¬p ∣ 5) (hj : ¬d ∣ j) :
    IsUnit ((1:ModGolden p e) - ↑(ratioU (ZMod (p^e))^j)) := by
  have hp' := (new_exponent hd hp).1
  have hn := unit_nat_mod (e:=e) hp' (mt (prime_fib_rank hd hp j).mp hj)
  have hz := hn.mul (delta_unit_mod (e:=e) hp' h5)
  rw [← ratioU_pow_sub] at hz
  exact isUnit_of_mul_isUnit_right hz

end FibonacciSample
