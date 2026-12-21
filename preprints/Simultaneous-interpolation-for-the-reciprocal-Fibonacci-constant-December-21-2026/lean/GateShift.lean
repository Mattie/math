module

public import GateRoots

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass
namespace FibFrame.Gates
open Packed

def rotate (j : ℤ) : GoldenField[X] →+* GoldenField[X] :=
  compRingHom (C (τ^j)*X)

theorem rotate_C (j : ℤ) (z : GoldenField) : rotate j (C z) = C z := C_comp
theorem rotate_X (j : ℤ) : rotate j X = C (τ^j) * X := X_comp

theorem rotate_add (j i : ℤ) (p : GoldenField[X]) :
    rotate j (rotate i p) = rotate (i+j) p := by
  simp only [rotate,coe_compRingHom_apply,comp_assoc,mul_comp,X_comp,C_comp,
    zpow_add₀ τ_ne,C_mul,mul_assoc]

theorem rotate_zero (p : GoldenField[X]) : rotate 0 p = p := by
  simp [rotate]

theorem rotate_inverse (i : ℤ) (p : GoldenField[X]) :
    rotate (-i) (rotate i p) = p := by rw [rotate_add,add_neg_cancel,rotate_zero]

theorem index_divisor {m : Mode} {r : ℕ} (hr : allowed m r) :
    divisor m (index m r) = divisor m r := by
  rw [divisor,divisor,(index_congruent hr).1,(index_congruent hr).2.1]

theorem index_step {m : Mode} {r : ℕ} (hr : allowed m r) :
    step m (index m r) = step m r := by rw [step,step,index_divisor hr]

theorem div_turn {m : Mode} {r : ℕ} (hr : allowed m r) :
    (if m.positive then ((r / divisor m r:ℕ):ℤ) else -((r / divisor m r:ℕ):ℤ)) =
      -((index m r / divisor m r:ℕ):ℤ) + shift m r * (step m r:ℤ) := by
  let d := divisor m r
  have hd : d ≠ 0 := by
    intro h
    have h' := (steps m r).2.1
    rw [show divisor m r = 0 from h,mul_zero] at h'
    cases m <;> simp [Mode.slope] at h'
  have he := Nat.div_mul_cancel (divisor_dvd hr)
  have hd' := divisor_dvd (index_bounds hr).2.2
  rw [index_divisor hr] at hd'
  have hi := Nat.div_mul_cancel hd'
  have hk := (steps m r).2.1
  apply mul_right_cancel₀ (show (divisor m r:ℤ) ≠ 0 by exact_mod_cast hd)
  rw [add_mul,neg_mul, mul_assoc (shift m r), ← Nat.cast_mul,← Nat.cast_mul,
    hi,hk]
  cases hp : m.positive
  · have h := (turn_neg hr hp).2
    simp only [shift,hp,Bool.false_eq_true,ite_false,neg_mul,← Nat.cast_mul,he]
    have h' : (index m r:ℤ) + 2*m.slope*turn m r = r := by exact_mod_cast h
    push_cast
    linear_combination h'
  · have h := (turn_pos hr hp).2.2
    simp only [shift,hp,ite_true,← Nat.cast_mul,he]
    rw [mul_comm (turn m r),← h]
    push_cast
    ring

theorem incl_root (m : Mode) : goldenOrderIncl (rootUnit m) = if m.positive then τ else τ⁻¹ := by
  unfold rootUnit
  split
  · rw [map_neg,map_pow,incl_alpha]; rfl
  · exact incl_q

theorem base_same (m : Mode) (i : ℕ) : seed (primary m,i) = seed (m,i) := by
  cases m <;> rfl

theorem coeff_turn {m : Mode} {r : ℕ} (hr : allowed m r) :
    goldenOrderIncl (coeff m r) =
      goldenOrderIncl (seedCoeff (m,index m r)) * (τ^shift m r)^step m r := by
  have h : goldenOrderIncl (rootUnit m ^ (r / divisor m r)) =
      goldenOrderIncl (q ^ (index m r / divisor m r)) * (τ^shift m r)^step m r := by
    rw [map_pow,incl_root,map_pow,incl_q,← zpow_natCast ((τ^shift m r)) (step m r),
      ← zpow_mul,show tau goldenAlpha = τ by rfl,inv_pow,← zpow_natCast τ (index m r / divisor m r),← zpow_neg,
      ← zpow_add₀ τ_ne,← div_turn hr]
    cases hp : m.positive <;> simp only [ite_true,Bool.false_eq_true,ite_false,zpow_neg,zpow_natCast,inv_pow]
  simp only [coeff,seedCoeff,signed,(index_congruent hr).2.2,index_divisor hr]
  split <;> simp only [map_neg,h,neg_mul]

theorem rotate_form (j : ℤ) (c : Bool) (e : ℕ) (z : GoldenField) :
    rotate j (form c e (z*(τ^j)^e)) =
      C ((τ^j)^(if c then 2*e else e)) * form c e z := by
  cases c <;>
    simp only [form,Bool.false_eq_true,ite_false,ite_true,map_add,map_sub,map_mul,map_pow,
      rotate_C,rotate_X,mul_pow, Nat.mul_comm 2 e,pow_mul] <;> ring

theorem translate {m : Mode} {r : ℕ} (hr : allowed m r) :
    rotate (shift m r) (G m r) = C ((τ^shift m r)^degree m r) * base (cell m r) := by
  rw [G,cell,base,base_same]
  change rotate _ ((poly m r).map goldenOrderIncl) =
    _ * (seed (m,index m r)).map goldenOrderIncl
  simp only [poly,seed,form_map,index_step hr,(index_congruent hr).1,coeff_turn hr]
  exact rotate_form _ _ _ _

end FibFrame.Gates
