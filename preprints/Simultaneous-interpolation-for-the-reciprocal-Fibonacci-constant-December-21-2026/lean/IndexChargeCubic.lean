module

public import IndexChargeExclude

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass FibonacciSample
namespace FibFrame.Gates

variable {p e d : ℕ}

theorem indexRoot_unit_three (h : IndexRootParameters p e d) (hd : 4 < d) :
    IsUnit (3:IndexRootRing p e d) := by
  apply indexRoot_map_unit h (RingHom.id _)
  intro h₃
  have h₄ : p ∣ Nat.fib 4 := by
    have hF : Nat.fib 4 = 3 := by decide
    rwa [hF]
  exact (Nat.not_dvd_of_pos_of_lt (by decide) hd) ((prime_fib_rank h.d_pos h.prime _).mp h₄)

private theorem indexCubic_unit {R : Type*} [CommRing R] (x z : R)
    (hx : x^2 = z^2) (hz : IsUnit z) (h₃ : IsUnit (3:R)) :
    IsUnit (x^2+z*x+z^2) := by
  have hf : (x^2+z*x+z^2)*(x^2-z*x+z^2) = 3*z^4 := by
    rw [hx]
    linear_combination -(z^2)*hx
  exact isUnit_of_mul_isUnit_left (hf ▸ (h₃.mul (hz.pow 4)))

theorem indexEval_unit_cubic {m : Mode} {r : ℕ}
    (h : IndexRootParameters p e d) (hd : 4 < d) (w : ℤ) (s : Bool) (hc : cut m r = true)
    (hh : ((indexRootPoint p e d w s : IndexRootRing p e d)^(step m r))^2 =
      (indexRootReduce p e d (coeff m r))^2) :
    IsUnit (indexEval p e d (w,s) (poly m r)) := by
  change IsUnit ((poly m r).eval₂ _ _)
  simp only [eval_poly,hc,ite_true,Nat.mul_comm 2 (step m r),pow_mul]
  exact indexCubic_unit _ _ hh ((coeff_unit m r).map _) (indexRoot_unit_three h hd)

theorem indexExclude_sixOther_fifth (h : IndexRootParameters p e d) (hd : 4 < d)
    (w : ℤ) (s : Bool) (r : ℕ) (hr : allowed .sixOther r) (hR : (r:ℤ)=3*w-6*d) :
    IsUnit (indexEval p e d (w,s) (poly .sixOther r)) := by
  have hc : cut .sixOther r = true := by
    simp [cut,Mode.slope]
    omega
  have h₂ := hr.2
  apply indexEval_unit_cubic h hd w s hc
  rw [indexGateCoeffEval h]
  by_cases he : 4 ∣ r
  · simp only [step,divisor,Mode.slope,split,minus,he,hc,ite_true,decide_true,Mode.positive,
      Nat.reduceMul,Nat.reduceDiv,pow_one]
    rw [show (2:ℕ)=2*1 by decide,indexPoint_power_even,indexZPower_pow]
    exact indexZPower_eq h _ _ ⟨2,by omega⟩
  · simp only [step,divisor,Mode.slope,split,minus,he,hc,ite_false,ite_true,decide_false,
      Mode.positive,Bool.false_eq_true,Nat.reduceMul,Nat.reduceDiv,add_zero]
    rw [← pow_mul,show (2*2:ℕ)=2*2 by decide,indexPoint_power_even,indexZPower_pow]
    exact indexZPower_eq h _ _ ⟨2,by omega⟩

theorem indexExclude_sixNeg_fifth (h : IndexRootParameters p e d) (hd : 4 < d)
    (w : ℤ) (s : Bool) (r : ℕ) (hr : allowed .sixNeg r) (hR : (r:ℤ)=6*d-3*w) :
    IsUnit (indexEval p e d (w,s) (poly .sixNeg r)) := by
  have hc : cut .sixNeg r = true := by
    simp [cut,Mode.slope]
    omega
  have h₄ := hr.2
  apply indexEval_unit_cubic h hd w s hc
  rw [indexGateCoeffEval h]
  simp only [step,divisor,Mode.slope,split,minus,hc,ite_true,ite_false,Mode.positive,
    Bool.false_eq_true,Nat.reduceMul,Nat.reduceDiv,pow_one,add_zero]
  rw [show (2:ℕ)=2*1 by decide,indexPoint_power_even,indexZPower_pow]
  exact indexZPower_eq h _ _ ⟨1,by omega⟩

end FibFrame.Gates
