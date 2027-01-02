module

public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Power sums in a prime field distinguish unordered quadruples with repetitions. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals

def Hits (U : Finset ℕ) :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U, ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ w ∈ U,
    a+b+c+d = x+y+z+w → a=x ∨ a=y ∨ a=z ∨ a=w

namespace Fourth

def mark (p i : ℕ) :=
  i + 4*p*(i^2%p + 4*p*(i^3%p + 4*p*(i^4%p)))

private lemma splitDigit {B a b u v : ℕ} (ha : a < B) (hu : u < B)
    (eq : a + B * b = u + B * v) : a = u ∧ b = v := by
  have h := congrArg (· % B) eq
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hu] at h
  subst u
  exact ⟨rfl, Nat.mul_left_cancel (by omega) (Nat.add_left_cancel eq)⟩

lemma inj {p a b : ℕ} (ha : a < p) (hb : b < p) (e : mark p a = mark p b) : a = b :=
  (splitDigit (B:=4*p) (a:=a) (u:=b) (by omega) (by omega) e).1

lemma bound {p a : ℕ} (ha : a < p) : mark p a < (4*p)^4 := by
  have hp : 0 < p := by omega
  have d (x y r : ℕ) (l : x < 4*p) (u : y < (4*p)^r) :
      x+4*p*y < (4*p)^(r+1) := by
    rw [pow_succ']
    have h := Nat.mul_le_mul_left (4*p) (show y+1 ≤ (4*p)^r from u)
    rw [Nat.mul_add, Nat.mul_one] at h
    omega
  have e (i : ℕ) : a^i%p < 4*p := by have := Nat.mod_lt (a^i) hp; omega
  exact d _ _ 3 (by omega) (d _ _ 2 (e 2) (d _ _ 1 (e 3) (by simpa using e 4)))

private lemma digits (p a b c d : ℕ) :
    mark p a + mark p b + mark p c + mark p d =
      a+b+c+d + 4*p*(a^2%p+b^2%p+c^2%p+d^2%p +
        4*p*(a^3%p+b^3%p+c^3%p+d^3%p + 4*p*(a^4%p+b^4%p+c^4%p+d^4%p))) := by
  unfold mark
  ring

private def poly {p : ℕ} (x s t r u : ZMod p) :=
  24*x^4 - 24*s*x^3 + 12*(s^2-t)*x^2 - 4*(s^3-3*s*t+2*r)*x +
  s^4 - 6*s^2*t + 3*t^2 + 8*s*r - 6*u

private lemma factor {p : ℕ} (x a b c d : ZMod p) :
    poly x (a+b+c+d) (a^2+b^2+c^2+d^2) (a^3+b^3+c^3+d^3) (a^4+b^4+c^4+d^4) =
      24*((x-a)*(x-b)*(x-c)*(x-d)) := by
  unfold poly
  ring

private lemma root {p : ℕ} [Fact p.Prime] (hp : 24 < p)
    {a b c d x y z w : ZMod p} (e : a+b+c+d=x+y+z+w)
    (s : a^2+b^2+c^2+d^2=x^2+y^2+z^2+w^2)
    (t : a^3+b^3+c^3+d^3=x^3+y^3+z^3+w^3)
    (u : a^4+b^4+c^4+d^4=x^4+y^4+z^4+w^4) :
    a=x ∨ a=y ∨ a=z ∨ a=w := by
  have nz : (24 : ZMod p) ≠ 0 := by
    have h := ZMod.val_natCast_of_lt hp
    rw [Nat.cast_ofNat] at h
    intro hz
    simp [hz] at h
  have h := factor a a b c d
  rw [e,s,t,u,factor] at h
  simpa only [sub_self, zero_mul, mul_zero, mul_eq_zero, nz, false_or, sub_eq_zero,
    or_assoc] using h

theorem hits {p : ℕ} [Fact p.Prime] (hp : 24 < p) :
    Hits ((Finset.range p).image (mark p)) := by
  intro a ha b hb c hc d hd x hx y hy z hz w hw eq
  simp only [Finset.mem_image, Finset.mem_range] at ha hb hc hd hx hy hz hw
  obtain ⟨a,ha,rfl⟩ := ha
  obtain ⟨b,hb,rfl⟩ := hb
  obtain ⟨c,hc,rfl⟩ := hc
  obtain ⟨d,hd,rfl⟩ := hd
  obtain ⟨x,hx,rfl⟩ := hx
  obtain ⟨y,hy,rfl⟩ := hy
  obtain ⟨z,hz,rfl⟩ := hz
  obtain ⟨w,hw,rfl⟩ := hw
  rw [digits,digits] at eq
  obtain ⟨e,f⟩ := splitDigit (by omega) (by omega) eq
  have lt (i j k l : ℕ) : i%p+j%p+k%p+l%p < 4*p := by
    have pos : 0 < p := by omega
    have := Nat.mod_lt i pos
    have := Nat.mod_lt j pos
    have := Nat.mod_lt k pos
    have := Nat.mod_lt l pos
    omega
  obtain ⟨s,f⟩ := splitDigit (lt _ _ _ _) (lt _ _ _ _) f
  obtain ⟨t,u⟩ := splitDigit (lt _ _ _ _) (lt _ _ _ _) f
  have castSum (i j : ℕ) (h : i=j) : (i:ZMod p)=j := congrArg Nat.cast h
  have e' := castSum _ _ e
  have s' := castSum _ _ s
  have t' := castSum _ _ t
  have u' := castSum _ _ u
  simp only [Nat.cast_add, ZMod.natCast_mod, Nat.cast_pow] at e' s' t' u'
  have lift (v : ℕ) (hv : v < p) (h : (a:ZMod p)=v) : mark p a = mark p v := by
    apply congrArg (mark p)
    simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hv] using congrArg ZMod.val h
  exact (root hp e' s' t' u').imp (lift _ hx)
    (Or.imp (lift _ hy) (Or.imp (lift _ hz) (lift _ hw)))

end Fourth

end Erdos406Runs.Intervals
