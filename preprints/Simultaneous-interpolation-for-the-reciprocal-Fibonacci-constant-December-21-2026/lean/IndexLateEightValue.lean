module

public import IndexEndCharge

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Polynomial FibonacciMass
open scoped BigOperators
namespace FibFrame.Gates

theorem indexLateEight_power_sub {R : Type*} [CommRing R] (a b : R) (k : ℕ) :
    a^k-b^k = (a-b)*(∑ j ∈ Finset.range k, a^j*b^(k-1-j)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hshift : (∑ j ∈ Finset.range k, a^j*b^(k+1-1-j)) =
        (∑ j ∈ Finset.range k, a^j*b^(k-1-j))*b := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      have hk := Finset.mem_range.mp hj
      rw [mul_assoc,← pow_succ,show k-1-j+1=k+1-1-j by omega]
    rw [Finset.sum_range_succ]
    rw [hshift,show k+1-1-k=0 by omega,pow_zero,mul_one,pow_succ a,pow_succ b]
    linear_combination b*ih

private theorem indexLateEight_qperiod {p e d : ℕ} (h : IndexRootParameters p e d)
    (he : e=(Nat.fib d).factorization p) (k : ℕ) (hk : 0 < k) (hp : k < p) :
    ∃ u : (IndexMoreRing p e d)ˣ,
      (indexRootReduce p (2*(2*e)) d Packed.q)^(d*k)-1 =
        (p:IndexMoreRing p e d)^e*u := by
  let f := indexRootReduce p (2*(2*e)) d
  let q := f Packed.q
  let S := ∑ j ∈ Finset.range k, (q^d)^j*(1:IndexMoreRing p e d)^(k-1-j)
  obtain ⟨u,hu⟩ := indexMore_qdiff (m:=2*(2*e)) h he
  have hq : indexMoreOne p e d (q^d) = 1 := by
    rw [map_pow]
    change (indexMoreReduce p (2*(2*e)) e d _ (f Packed.q))^d = 1
    rw [indexMoreReduce_coeff,h.z_coeff,← pow_mul,show 2*d=d+d by omega,pow_add]
    have hz := congrArg Units.val h.z_neg
    simp only [Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one] at hz
    rw [hz]
    ring
  have hS : IsUnit S := by
    apply indexMoreOne_unit
    have hsk : indexMoreOne p e d S = (k:IndexRootRing p e d) := by
      simp [S,map_sum,hq]
    rw [hsk]
    exact indexRoot_map_unit h (RingHom.id _) (Nat.not_dvd_of_pos_of_lt hk hp)
  refine ⟨u*hS.unit,?_⟩
  change q^(d*k)-1 = _
  calc
    q^(d*k)-1 = (q^d)^k-(1:IndexMoreRing p e d)^k := by rw [pow_mul q d k,one_pow]
    _ = (q^d-1)*S := indexLateEight_power_sub _ _ _
    _ = _ := by
      rw [show q^d-1 = (p:IndexMoreRing p e d)^e*u from hu,Units.val_mul,hS.unit_spec]
      ring

theorem indexLateEight_parent_six {r : ℕ} (hr : allowed .sixNeg r) :
    poly .sixNeg r ∣ (X:Packed.O[X])^12-C (Packed.q^r) := by
  have h4 : 4 ∣ r := hr.2
  let a : Packed.O[X] := X^3
  let b : Packed.O[X] := C (Packed.q^(r/4))
  have hx : a^4=(X:Packed.O[X])^12 := (pow_mul (X:Packed.O[X]) 3 4).symm
  have hc : b^4=C (Packed.q^r) := calc
    b^4 = C ((Packed.q^(r/4))^4) := (map_pow (C : Packed.O →+* Packed.O[X]) _ 4).symm
    _ = C (Packed.q^r) := by rw [← pow_mul Packed.q (r/4) 4,show r/4*4=r by omega]
  have hp : indexParent .sixNeg r=a-b := by
    simp only [a,b,indexParent,indexParentDegree,indexParentCoeff,Mode.slope,split,minus,signed,
      rootUnit,Mode.positive,Bool.false_eq_true,ite_false,Nat.reduceMul,Nat.reduceDiv]
  exact (indexParent_dvd hr).trans (by
    rw [hp,← hx,← hc]
    exact ⟨_,indexLateEight_power_sub a b 4⟩)
theorem indexLateEight_parent_eight {r : ℕ} (hr : allowed .eightNeg r) :
    poly .eightNeg r ∣ (X:Packed.O[X])^16-C (Packed.q^r) := by
  have h2 : 2 ∣ r := hr.2
  apply (indexParent_dvd hr).trans
  by_cases h4 : 4 ∣ r
  · have hp : indexParent .eightNeg r = (X:Packed.O[X])^4-C (-(Packed.q^(r/4))) := by
      simp only [indexParent,indexParentDegree,indexParentCoeff,Mode.slope,split,minus,h4,ite_true,
        decide_true,signed,rootUnit,Mode.positive,Bool.false_eq_true,ite_false,Nat.reduceMul,Nat.reduceDiv]
    rw [hp]
    have hh : ((X:Packed.O[X])^4)^4-(C (-(Packed.q^(r/4))))^4 = X^16-C (Packed.q^r) := by
      rw [← pow_mul,← map_pow,neg_pow,show (-1:Packed.O)^4=1 by ring,one_mul,
        ← pow_mul,show r/4*4=r by omega]
    rw [← hh]
    exact ⟨_,indexLateEight_power_sub _ _ _⟩
  · have hp : indexParent .eightNeg r = (X:Packed.O[X])^8-C (Packed.q^(r/2)) := by
      simp only [indexParent,indexParentDegree,indexParentCoeff,Mode.slope,split,minus,h4,ite_false,
        decide_false,signed,rootUnit,Mode.positive,Bool.false_eq_true,Nat.reduceMul,Nat.reduceDiv]
    rw [hp]
    have hh : ((X:Packed.O[X])^8)^2-(C (Packed.q^(r/2)))^2 = X^16-C (Packed.q^r) := by
      rw [← pow_mul,← map_pow,← pow_mul,show r/2*2=r by omega]
    rw [← hh]
    exact ⟨_,indexLateEight_power_sub _ _ _⟩

theorem indexLateEight_value {p e d r b k l : ℕ} (h : IndexRootParameters p e d)
    (he : e=(Nat.fib d).factorization p) (hr : allowed .eightNeg r)
    (hk : 0 < k) (hp : k < p) (hExp : r*l=b+d*k)
    (x : IndexMoreRing p e d)
    (hx : (poly .eightNeg r).eval₂ (indexRootReduce p (2*(2*e)) d) x = 0) :
    ∃ M : (IndexMoreRing p e d)ˣ,
      (X^(16*l)-C (Packed.q^b) : Packed.O[X]).eval₂ (indexRootReduce p (2*(2*e)) d) x =
        (p:IndexMoreRing p e d)^e*M := by
  let f := indexRootReduce p (2*(2*e)) d
  let q := f Packed.q
  have hq : IsUnit q := (rootUnit_inv .eightNeg).map f
  obtain ⟨u,hu⟩ := indexLateEight_qperiod h he k hk hp
  have hs := map_dvd (eval₂RingHom f x) (indexLateEight_parent_eight hr)
  rw [show eval₂RingHom f x (poly .eightNeg r) = 0 from hx,zero_dvd_iff] at hs
  have hx' : x^16=q^r := by
    simpa only [map_sub,map_pow,coe_eval₂RingHom,eval₂_X,eval₂_C,sub_eq_zero] using hs
  refine ⟨(hq.pow b).unit*u,?_⟩
  simp only [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,map_pow,Units.val_mul,IsUnit.unit_spec]
  change x^(16*l)-q^b = (p:IndexMoreRing p e d)^e*(q^b*u)
  rw [pow_mul x 16 l,hx',← pow_mul q r l,hExp,pow_add q b (d*k)]
  change q^b*q^(d*k)-q^b = _
  linear_combination q^b*hu

end FibFrame.Gates
