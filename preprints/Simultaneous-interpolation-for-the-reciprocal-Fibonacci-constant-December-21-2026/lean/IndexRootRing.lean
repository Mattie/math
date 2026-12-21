module

public import IndexRadical

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciSample FibonacciPrimary
namespace FibFrame

def indexRootDegree (d : ℕ) : ℕ := if Even d then 4 else 2

theorem indexRootDegree_ne (d : ℕ) : indexRootDegree d ≠ 0 := by
  unfold indexRootDegree
  split <;> decide

def indexRootCoeff (p e d : ℕ) : (ModGolden p e)ˣ :=
  let q := ratioU (ZMod (p^e))
  if Even d then q else -(q^((d+1)/2))

abbrev IndexRootRing (p e d : ℕ) :=
  indexRadical (indexRootDegree d) (indexRootCoeff p e d)

def indexRootBase (p e d : ℕ) : ModGolden p e →+* IndexRootRing p e d := algebraMap _ _

def indexRootReduce (p e d : ℕ) : Packed.O →+* IndexRootRing p e d :=
  (indexRootBase p e d).comp (reduce p e)

def indexRootY (p e d : ℕ) : (IndexRootRing p e d)ˣ :=
  indexRadical_unit _ _ (indexRootDegree_ne d)

def indexRootZ (p e d : ℕ) : (IndexRootRing p e d)ˣ := indexRootY p e d ^ 2

theorem indexRootY_pow (p e d : ℕ) :
    indexRootY p e d ^ indexRootDegree d =
      (indexRootCoeff p e d).map (indexRootBase p e d).toMonoidHom :=
  indexRadical_unit_pow _ _ (indexRootDegree_ne d)

theorem indexRoot_qpow (p e d : ℕ) (hD : 0 < d) (hp : p ∈ newPrimes d)
    (h5 : ¬p ∣ 5) (hE : 0 < e) (he : e ≤ (Nat.fib d).factorization p) :
    (ratioU (ZMod (p^e)))^d = 1 := by
  rw [← q_order hD hp h5 hE he]
  exact pow_orderOf_eq_one _

private theorem indexRoot_odd_sq (p e d : ℕ) (hd : ¬ Even d)
    (hq : (ratioU (ZMod (p^e)))^d = 1) :
    (-(ratioU (ZMod (p^e))^((d+1)/2)))^2 = ratioU (ZMod (p^e)) := by
  rw [neg_sq,← pow_mul,show ((d+1)/2)*2 = d+1 by
    rw [Nat.even_iff] at hd; omega,pow_succ,hq,one_mul]

theorem indexRootZ_sq (p e d : ℕ) (hD : 0 < d) (hp : p ∈ newPrimes d)
    (h5 : ¬p ∣ 5) (hE : 0 < e) (he : e ≤ (Nat.fib d).factorization p) :
    indexRootZ p e d ^ 2 = (ratioU (ZMod (p^e))).map (indexRootBase p e d).toMonoidHom := by
  have h := indexRootY_pow p e d
  by_cases hd : Even d
  · simpa only [indexRootDegree,indexRootCoeff,hd,ite_true,indexRootZ,← pow_mul,
      show 2*2=4 by decide] using h
  · simp only [indexRootDegree,indexRootCoeff,hd,ite_false] at h
    rw [indexRootZ,h,← map_pow,indexRoot_odd_sq p e d hd (indexRoot_qpow p e d hD hp h5 hE he)]

theorem indexRootZ_coeff (p e d : ℕ) (hD : 0 < d) (hp : p ∈ newPrimes d)
    (h5 : ¬p ∣ 5) (hE : 0 < e) (he : e ≤ (Nat.fib d).factorization p) :
    indexRootReduce p e d Packed.q = (indexRootZ p e d : IndexRootRing p e d)^2 := by
  rw [← Units.val_pow_eq_pow_val,indexRootZ_sq p e d hD hp h5 hE he]
  simp only [indexRootReduce,RingHom.comp_apply,indexReduce_q,Units.coe_map,RingHom.coe_toMonoidHom]

theorem indexRootZ_neg_one (p e d : ℕ) (hD : 0 < d) (hp : p ∈ newPrimes d)
    (h2 : ¬p ∣ 2) (h5 : ¬p ∣ 5) (hE : 0 < e) (he : e ≤ (Nat.fib d).factorization p) :
    indexRootZ p e d ^ d = -1 := by
  let Q := ratioU (ZMod (p^e))
  by_cases hd : Even d
  · have hn : 2*(d/2) = d := Nat.mul_div_cancel' hd.two_dvd
    have hz := qpow_plus_zero_test (j:=d/2) hD hp h2 h5 hE he
    have hm : Q^(d/2) = -1 := by
      apply Units.ext
      change ((Q^(d/2)):ModGolden p e) = -1
      have H := hz.mpr ⟨by rw [hn],fun h => by
        have hh := Nat.le_of_dvd (show 0 < d/2 by omega) h
        omega⟩
      exact eq_neg_of_add_eq_zero_right (by simpa [add_comm,Q] using H)
    have hh : indexRootZ p e d ^ d = (indexRootZ p e d ^ 2)^(d/2) := by rw [← pow_mul,hn]
    rw [hh,indexRootZ_sq p e d hD hp h5 hE he,← map_pow,hm]
    apply Units.ext
    simp
  · have hz := indexRootY_pow p e d
    simp only [indexRootDegree,indexRootCoeff,hd,ite_false] at hz
    change indexRootY p e d ^ 2 = _ at hz
    rw [indexRootZ,hz,← map_pow]
    have ho : Odd d := Nat.not_even_iff_odd.mp hd
    rw [ho.neg_pow,pow_right_comm,indexRoot_qpow p e d hD hp h5 hE he,one_pow]
    apply Units.ext
    simp

theorem indexQ_order_map {p e d : ℕ} (hD : 0 < d) (hp : p ∈ newPrimes d)
    (h5 : ¬p ∣ 5) (hE : 0 < e) (he : e ≤ (Nat.fib d).factorization p)
    {R : Type*} [CommRing R] [Nontrivial R] (f : ModGolden p e →+* R) :
    orderOf ((ratioU (ZMod (p^e))).map f.toMonoidHom) = d := by
  let Q := (ratioU (ZMod (p^e))).map f.toMonoidHom
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    rw [← map_pow,indexRoot_qpow p e d hD hp h5 hE he,map_one]
  · by_contra h
    have hu := (unit_one_sub_qpow (e:=e) hD hp h5 h).map f
    have hh := congrArg Units.val (pow_orderOf_eq_one Q)
    change (Q^orderOf Q : Rˣ).val = 1 at hh
    change IsUnit (f (1 - ((ratioU (ZMod (p^e)))^orderOf Q).val)) at hu
    rw [map_sub,map_one,← RingHom.coe_toMonoidHom f,← Units.coe_map,map_pow,hh,sub_self] at hu
    exact not_isUnit_zero hu

theorem index_order_twice {R : Type*} [CommRing R] (z : Rˣ) (d : ℕ)
    (hd : 0 < d) (h₂ : orderOf (z^2) = d) (hn : z^d = -1) (hc : (-1:R) ≠ 1) :
    orderOf z = 2*d := by
  have ha := orderOf_pow_dvd (x := z) 2
  rw [h₂] at ha
  have hb : orderOf z ∣ 2*d := by
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm,pow_mul,hn]
    simp
  obtain ⟨k,hk⟩ := ha
  obtain ⟨l,hl⟩ := hb
  have he : 2 = k*l := by
    apply Nat.eq_of_mul_eq_mul_left hd
    linear_combination hl + l*hk
  have hk' : k ≤ 2 := Nat.le_of_dvd (by decide) ⟨l,he⟩
  have hk0 : k ≠ 0 := by intro hz; simp [hz] at he
  have hk1 : k ≠ 1 := by
    intro hz
    have hh := pow_orderOf_eq_one z
    rw [hk,hz,mul_one,hn] at hh
    exact hc (congrArg Units.val hh)
  have hk2 : k = 2 := by omega
  rw [hk,hk2,Nat.mul_comm]

end FibFrame
