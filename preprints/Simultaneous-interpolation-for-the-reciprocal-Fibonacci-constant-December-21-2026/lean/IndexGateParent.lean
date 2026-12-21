module

public import IndexGateRankUnit

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates
open Packed

def indexParentDegree (m : Mode) (r : ℕ) : ℕ := 2*m.slope / split m r

def indexParentCoeff (m : Mode) (r : ℕ) : O :=
  signed (minus m r) (rootUnit m ^ (r / split m r))

def indexParent (m : Mode) (r : ℕ) : O[X] :=
  X^(indexParentDegree m r) - C (indexParentCoeff m r)

theorem indexParent_exp (m : Mode) (r : ℕ) :
    step m r * indexCutDegree m r = indexParentDegree m r := by
  have hs : 0 < split m r := by
    cases m <;> simp [split] <;> split_ifs <;> omega
  have h := (steps m r).2.1
  change step m r * (split m r * indexCutDegree m r) = 2*m.slope at h
  unfold indexParentDegree
  rw [← h,show step m r * (split m r * indexCutDegree m r) =
    (step m r * indexCutDegree m r) * split m r by ring,Nat.mul_div_cancel _ hs]

theorem indexParent_coeff {m : Mode} {r : ℕ} (hr : allowed m r) :
    coeff m r ^ indexCutDegree m r = indexParentCoeff m r := by
  have hs : 0 < split m r := by
    cases m <;> simp [split] <;> split_ifs <;> omega
  have hh := Nat.div_mul_cancel (divisor_dvd hr)
  change r / divisor m r * (split m r * indexCutDegree m r) = r at hh
  have hR : r / divisor m r * indexCutDegree m r = r / split m r := by
    calc
      r / divisor m r * indexCutDegree m r = ((r / divisor m r * indexCutDegree m r) * split m r) / split m r := (Nat.mul_div_cancel _ hs).symm
      _ = r / split m r := by
        apply congrArg (fun k : ℕ => k / split m r)
        calc
          _ = r / divisor m r * (split m r * indexCutDegree m r) := by ring
          _ = r := hh
  unfold coeff indexParentCoeff
  have h := hR
  cases hc : cut m r
  · simp only [indexCutDegree,hc,Bool.false_eq_true,ite_false,pow_one,mul_one] at h ⊢
    rw [h]
  · simp only [indexCutDegree,hc,ite_true] at h ⊢
    unfold signed
    split <;> rw [← h,pow_mul]; ring

theorem indexParent_dvd {m : Mode} {r : ℕ} (hr : allowed m r) : poly m r ∣ indexParent m r := by
  have h := form_dvd (cut m r) (step m r) (coeff m r)
  change poly m r ∣ X^(step m r * indexCutDegree m r)-C (coeff m r ^ indexCutDegree m r) at h
  rwa [indexParent_exp,indexParent_coeff hr] at h

theorem indexParent_fact {m : Mode} {r : ℕ} (hr : allowed m r) :
    indexParent m r = if cut m r then (X^(step m r)-C (coeff m r)) * poly m r else poly m r := by
  unfold indexParent
  rw [← indexParent_coeff hr,← indexParent_exp]
  cases h : cut m r
  · simp [indexCutDegree,h,poly,form]
  · simp only [indexCutDegree,h,ite_true,poly,form,C_pow]
    ring

theorem indexParent_of_root {R : Type*} [CommRing R] (f : O →+* R) (x : R)
    {m : Mode} {r : ℕ} (hr : allowed m r) (h : (poly m r).eval₂ f x = 0) :
    x^(indexParentDegree m r) = f (indexParentCoeff m r) := by
  have hh := map_dvd (eval₂RingHom f x) (indexParent_dvd hr)
  rw [show eval₂RingHom f x (poly m r) = 0 from h,zero_dvd_iff,indexParent,map_sub,map_pow,sub_eq_zero] at hh
  simpa only [coe_eval₂RingHom,eval₂_X,eval₂_C] using hh

theorem indexRoot_of_parent {R : Type*} [CommRing R] (f : O →+* R) (x : R)
    {m : Mode} {r : ℕ} (hr : allowed m r)
    (h : x^(indexParentDegree m r) = f (indexParentCoeff m r))
    (hcut : cut m r = true → IsUnit (x^(step m r) - f (coeff m r))) :
    (poly m r).eval₂ f x = 0 := by
  have hh : eval₂RingHom f x (indexParent m r) = 0 := by
    simp only [indexParent,map_sub,map_pow,coe_eval₂RingHom,eval₂_X,eval₂_C,h,sub_self]
  rw [indexParent_fact hr] at hh
  cases hm : cut m r
  · simpa [hm] using hh
  · simp only [hm,ite_true,map_mul,map_sub,map_pow,coe_eval₂RingHom,eval₂_X,eval₂_C] at hh
    exact (hcut hm).mul_right_eq_zero.mp hh

theorem indexEval_unit_of_parent {p e d : ℕ} (a : IndexLabel)
    {m : Mode} {r : ℕ} (hr : allowed m r)
    (hu : IsUnit (indexEval p e d a (indexParent m r))) :
    IsUnit (indexEval p e d a (poly m r)) := by
  obtain ⟨c,hc⟩ := indexParent_dvd hr
  rw [hc,map_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

end FibFrame.Gates
