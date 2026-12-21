module

public import RawCode
public import MassCore
public import Mathlib.Algebra.Polynomial.Monic

@[expose] public section

/- Simultaneous conventions for all eight families of interpolation moduli.
The signs are relative to q, not to the positive real root. -/
set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates
open Packed

def allowed (m : Mode) (r : ℕ) : Prop := 0 < r ∧ match m with
  | .eightNeg | .sixOther => 2 ∣ r
  | .sixNeg => 4 ∣ r
  | .twoPos => r % 4 = 2
  | _ => True

instance (m : Mode) (r : ℕ) : Decidable (allowed m r) := by
  cases m <;> unfold allowed <;> infer_instance

def cut (m : Mode) (r : ℕ) : Bool := m.slope == 6 && r % 3 == 0

/-- Denominator of the binomial exponent before the cubic cut. -/
def split (m : Mode) (r : ℕ) : ℕ :=
  match m with
  | .eightPos | .sixPos => if 2 ∣ r then 2 else 1
  | .eightNeg | .sixOther => if 4 ∣ r then 4 else 2
  | .sixNeg => 4
  | .twoPos => 2
  | .onePos | .oneNeg => 1

def minus (m : Mode) (r : ℕ) : Bool :=
  match m with
  | .eightPos | .sixPos => decide (2 ∣ r)
  | .eightNeg | .sixOther => decide (4 ∣ r)
  | .twoPos => true
  | _ => false

def divisor (m : Mode) (r : ℕ) := split m r * if cut m r then 3 else 1
def step (m : Mode) (r : ℕ) := 2*m.slope / divisor m r
def degree (m : Mode) (r : ℕ) := if cut m r then 2*step m r else step m r

def rootUnit (m : Mode) : O := if m.positive then -(alpha^2) else q
def signed {R : Type*} [CommRing R] (s : Bool) (z : R) := if s then -z else z
def coeff (m : Mode) (r : ℕ) := signed (minus m r) (rootUnit m ^ (r / divisor m r))

def form {R : Type*} [CommRing R] (c : Bool) (e : ℕ) (z : R) : R[X] :=
  if c then X^(2*e)+C z*X^e + C (z^2) else X^e - C z

def poly (m : Mode) (r : ℕ) : O[X] := form (cut m r) (step m r) (coeff m r)

theorem eval_poly {R : Type*} [CommRing R] (f : O →+* R) (x : R) (m : Mode) (r : ℕ) :
    (poly m r).eval₂ f x = if cut m r then x^(2*step m r) + f (coeff m r)*x^(step m r) +
      f (coeff m r)^2 else x^(step m r) - f (coeff m r) := by
  unfold poly form
  split <;> simp [eval₂_pow]

theorem form_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (c : Bool) (e : ℕ) (z : R) :
    (form c e z).map f = form c e (f z) := by
  cases c <;> simp [form]

theorem form_dvd {R : Type*} [CommRing R] (c : Bool) (e : ℕ) (z : R) :
    form c e z ∣ X ^ (e*(if c then 3 else 1)) - C (z ^ (if c then 3 else 1 : ℕ)) := by
  cases c
  · simp [form]
  · refine ⟨X^e-C z, ?_⟩
    simp only [form,ite_true, Nat.mul_comm 2 e, pow_mul, map_pow]
    ring

theorem alpha_relation : alpha ^ 2 = alpha + 1 := by
  apply QuadraticAlgebra.ext <;> decide +kernel

theorem q_inverse : (-(alpha^2)) * q = 1 := by
  apply QuadraticAlgebra.ext <;> decide +kernel

theorem rootUnit_inv (m : Mode) : IsUnit (rootUnit m) := by
  have hu : IsUnit (-(alpha^2)) := ⟨⟨_,_,q_inverse,(mul_comm ..).trans q_inverse⟩,rfl⟩
  have hv : IsUnit q := ⟨⟨_,_,(mul_comm ..).trans q_inverse,q_inverse⟩,rfl⟩
  unfold rootUnit
  split <;> assumption

theorem coeff_unit (m : Mode) (r : ℕ) : IsUnit (coeff m r) := by
  unfold coeff signed
  split
  · exact ((rootUnit_inv m).pow _).neg
  · exact (rootUnit_inv m).pow _

end FibFrame.Gates
