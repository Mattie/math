module

public import IndexGatePrime

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates
open Packed

def indexCutDegree (m : Mode) (r : ℕ) : ℕ := if cut m r then 3 else 1

theorem indexSign_pow_split {R : Type*} [CommRing R]
    (m : Mode) (r : ℕ) (a : R) : signed (minus m r) a ^ split m r = a ^ split m r := by
  cases m <;> simp [minus,split,signed] <;> split_ifs <;> ring

/-- Any root of a selected gate is a root of its full, unsigned binomial. -/
theorem indexGate_power {R : Type*} [CommRing R] (f : O →+* R) (x : R)
    {m : Mode} {r : ℕ} (hr : allowed m r) (hz : (poly m r).eval₂ f x = 0) :
    x^(2*m.slope) = (f (rootUnit m))^r := by
  let e := step m r
  let c := indexCutDegree m r
  let s := split m r
  let z := f (coeff m r)
  have hD : divisor m r = s*c := rfl
  have hE : e*(s*c) = 2*m.slope := by rw [← hD]; exact (steps m r).2.1
  have hR : (r/divisor m r)*(s*c) = r := by
    rw [← hD,Nat.div_mul_cancel (divisor_dvd hr)]
  have he := map_dvd (eval₂RingHom f x) (form_dvd (cut m r) e (coeff m r))
  change (poly m r).eval₂ f x ∣ _ at he
  rw [hz,zero_dvd_iff,map_sub,map_pow,sub_eq_zero] at he
  simp only [coe_eval₂RingHom,eval₂_X,eval₂_C,map_pow] at he
  change x^(e*c) = z^c at he
  have hh := congrArg (fun a : R => a^s) he
  rw [← pow_mul,← pow_mul,show e*c*s = 2*m.slope by rw [mul_assoc,Nat.mul_comm c s,hE]] at hh
  rw [show c*s=s*c from Nat.mul_comm _ _,pow_mul _ s c] at hh
  have hZ : z^s = (f (rootUnit m))^((r/divisor m r)*s) := by
    unfold z coeff
    rw [show f (signed (minus m r) (rootUnit m ^ (r / divisor m r))) =
      signed (minus m r) (f (rootUnit m ^ (r / divisor m r))) by
        unfold signed; split <;> simp]
    rw [indexSign_pow_split,map_pow,← pow_mul]
  rw [hZ,← pow_mul,mul_assoc,hR] at hh
  exact hh

def indexGateNumerator (m : Mode) (r : ℕ) (w : ℤ) : ℤ :=
  if m.positive then (m.slope:ℤ)*w-2*r else (m.slope:ℤ)*w+2*r

theorem indexUnit_coeff_t {R : Type*} [CommRing R] (f : O →+* R)
    (z : Rˣ) (hq : f q = (z:R)^2) :
    f t = (z^(-2:ℤ):Rˣ).val := by
  have h₁ : f t * (z:R)^2 = 1 := by rw [← hq,← map_mul,show t*q=1 from q_inverse,map_one]
  have h₂ : (z^(-2:ℤ):Rˣ).val * (z:R)^2 = 1 := by
    rw [← Units.val_pow_eq_pow_val,← Units.val_mul,← zpow_natCast,← zpow_add]
    norm_num
  exact (z.isUnit.pow 2).mul_left_injective (h₁.trans h₂.symm)

theorem indexUnit_coeff_rootUnit {R : Type*} [CommRing R] (f : O →+* R)
    (z : Rˣ) (hq : f q = (z:R)^2) (m : Mode) (r : ℕ) :
    (f (rootUnit m))^r = (z ^ (if m.positive then -(2*(r:ℤ)) else 2*r)).val := by
  unfold rootUnit
  split
  · rw [show f (-alpha^2) = (z^(-2:ℤ)).val from indexUnit_coeff_t f z hq,
      ← Units.val_pow_eq_pow_val,← zpow_natCast,← zpow_mul]
    congr 2
  · rw [hq,← Units.val_pow_eq_pow_val,← Units.val_pow_eq_pow_val,← pow_mul,
      show (2:ℤ)*(r:ℤ) = ((2*r:ℕ):ℤ) by push_cast; rfl,zpow_natCast]

theorem indexGate_rank {R : Type*} [CommRing R] (f : O →+* R) (x z : Rˣ)
    (d : ℕ) (w : ℤ) (hz : orderOf z = 2*d) (hq : f q = (z:R)^2)
    (hx : x^(2:ℤ) = z^(-w)) {m : Mode} {r : ℕ} (hr : allowed m r)
    (hZero : (poly m r).eval₂ f x = 0) : (2*(d:ℤ)) ∣ indexGateNumerator m r w := by
  have h := indexGate_power f (x:R) hr hZero
  rw [← Units.val_pow_eq_pow_val,pow_mul,show x ^ (2:ℕ) = z^(-w) from hx,
    ← zpow_natCast (z^(-w)),← zpow_mul,indexUnit_coeff_rootUnit f z hq m r] at h
  have hh := Int.modEq_iff_dvd.mp (zpow_eq_zpow_iff_modEq.mp (Units.ext h))
  rw [hz,Nat.cast_mul,Nat.cast_ofNat] at hh
  unfold indexGateNumerator
  split <;> rename_i ht <;> simp [ht] at hh <;> convert hh using 1 <;> ring

theorem indexEval_unit_of_not_rank {p e d : ℕ} (h : IndexRootParameters p e d)
    (a : IndexLabel) {m : Mode} {r : ℕ} (hr : allowed m r)
    (hn : ¬ (2*(d:ℤ)) ∣ indexGateNumerator m r a.1) :
    IsUnit (indexEval p e d a (poly m r)) := by
  apply indexUnit_of_fields
  intro K _ f hx
  let g := f.comp (indexRootReduce p e d)
  let x := (indexRootPoint p e d a.1 a.2).map f.toMonoidHom
  let z := (indexRootZ p e d).map f.toMonoidHom
  apply hn
  apply indexGate_rank g x z d a.1 (indexRoot_order_map h f)
  · change f (indexRootReduce p e d q) = (f (indexRootZ p e d : IndexRootRing p e d))^2
    rw [h.z_coeff,map_pow]
  · change ((indexRootPoint p e d a.1 a.2).map f.toMonoidHom)^(2:ℤ) =
      ((indexRootZ p e d).map f.toMonoidHom)^(-a.1)
    rw [← map_zpow,← map_zpow,indexRootPoint_sq]
  · exact hr
  · change (poly m r).eval₂ ((f.comp (indexRootReduce p e d))) (f (indexRootPoint p e d a.1 a.2)) = 0
    rw [← hom_eval₂]
    exact hx

theorem indexRootPoint_advance {p e d : ℕ} (w k : ℤ) (s : Bool) :
    ((indexRootZ p e d)^(-2*k) * indexRootPoint p e d w s : (IndexRootRing p e d)ˣ) =
      indexRootPoint p e d (w+4*k) s := by
  unfold indexRootPoint indexRootZ
  rw [← zpow_natCast (indexRootY p e d),← zpow_mul]
  cases s <;> simp only [ite_false,ite_true,Bool.false_eq_true,mul_neg,← zpow_add] <;> congr 2 <;> ring

theorem indexRootPoint_advanceNat {p e d : ℕ} (h : IndexRootParameters p e d)
    (w : ℤ) (k : ℕ) (s : Bool) :
    (indexRootReduce p e d t)^k * (indexRootPoint p e d w s : IndexRootRing p e d) =
      (indexRootPoint p e d (w+4*(k:ℤ)) s : IndexRootRing p e d) := by
  rw [indexUnit_coeff_t _ _ h.z_coeff,← Units.val_pow_eq_pow_val,← zpow_natCast,← zpow_mul,← Units.val_mul,
    indexRootPoint_advance]

end FibFrame.Gates
