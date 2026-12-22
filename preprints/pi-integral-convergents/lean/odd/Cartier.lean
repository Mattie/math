module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Odd-prime survival under polynomial integration

The finite criterion `PiIntegral.denominator_iff` detects exactly when an odd
prime p with A+B < p² and A%p+B%p < p survives in a reduced rational.
The compressed integral uses a canonical quotient in ℤ[X]. The proof does not
use positivity, asymptotics, or a bound on the number of exceptional primes.
-/

open Polynomial

namespace PiIntegral

noncomputable section

section Coeff

variable {R : Type*} [CommRing R] {p : ℕ}

/-- Select the coefficients of degrees p−1, 2p−1, 3p−1, ... in order. -/
def cartier (p : ℕ) (f : R[X]) : R[X] :=
  (contract p (X * f)).divX

theorem coeff_cartier (hp : p ≠ 0) (f : R[X]) (j : ℕ) :
    (cartier p f).coeff j = f.coeff ((j+1)*p-1) := by
  rw [cartier, coeff_divX, coeff_contract hp]
  have hpos : 1 ≤ (j+1)*p := Nat.mul_pos (Nat.succ_pos _) (Nat.pos_of_ne_zero hp)
  calc
    (X*f).coeff ((j+1)*p) = (X*f).coeff (((j+1)*p-1)+1) := by
      rw [Nat.sub_add_cancel hpos]
    _ = _ := coeff_X_mul _ _

private theorem X_mul_cartier (hp : p ≠ 0) (f : R[X]) :
    X * cartier p f = contract p (X * f) := by
  have h := X_mul_divX_add (contract p (X*f))
  rw [coeff_contract hp, zero_mul, coeff_X_mul_zero, map_zero, add_zero] at h
  exact h

/-- The factor expanded by x ↦ xᵖ comes out of the selector. -/
theorem cartier_mul_expand [IsDomain R] (hp : p ≠ 0) (f g : R[X]) :
    cartier p (f * expand R p g) = cartier p f * g := by
  apply mul_left_cancel₀ (X_ne_zero (R := R))
  rw [X_mul_cartier hp, ← mul_assoc X f, contract_mul_expand hp,
      ← mul_assoc X (cartier p f), X_mul_cartier hp]

private theorem cartier_sub (hp : p ≠ 0) (f g : R[X]) :
    cartier p (f-g) = cartier p f - cartier p g := by
  ext j
  simp only [coeff_cartier hp, coeff_sub]

/-- Above the last possible selected coefficient the output vanishes. -/
theorem natDegree_cartier_le (hp : p ≠ 0) {f : R[X]} {n : ℕ}
    (h : f.natDegree + 1 < (n+2)*p) : (cartier p f).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff_cartier hp]
  apply coeff_eq_zero_of_natDegree_lt
  have hmul : (n+2)*p ≤ (j+1)*p := Nat.mul_le_mul_right p (by omega)
  omega

end Coeff

section Prime

variable {p : ℕ} [pp : Fact p.Prime]

private theorem pole_mul :
    ((1 + X^2 : (ZMod p)[X])^(p-1)) * (1 + X^2) = 1 + X^(2*p) := by
  rw [← pow_succ, Nat.sub_add_cancel pp.out.pos, add_pow_char, one_pow, ← pow_mul]

private theorem pole_even_coeff (k : ℕ) (hk : k < p) :
    ((1 + X^2 : (ZMod p)[X])^(p-1)).coeff (2*k) = (-1)^k := by
  induction k with
  | zero => simp [coeff_zero_eq_eval_zero]
  | succ k ih =>
    have h := congrArg (fun F : (ZMod p)[X] => F.coeff (2*k+2)) (pole_mul (p:=p))
    change ((_ * _ : (ZMod p)[X]).coeff _) = ((1 + X^(2*p) : (ZMod p)[X]).coeff _) at h
    rw [mul_add, mul_one, coeff_add, coeff_mul_X_pow, coeff_add, coeff_one, coeff_X_pow,
        ite_eq_right (by omega), ite_eq_right (by omega), zero_add] at h
    rw [Nat.mul_succ, pow_succ (-1 : ZMod p) k, mul_neg_one, ← ih (by omega)]
    exact eq_neg_of_add_eq_zero_left h

/-- Coefficient extraction from the pole contributes the quadratic sign at −1. -/
theorem cartier_pole (hp : Odd p) :
    cartier p ((1 + X^2 : (ZMod p)[X])^(p-1)) = C ((-1)^((p-1)/2)) := by
  have hd : (cartier p ((1 + X^2 : (ZMod p)[X])^(p-1))).natDegree ≤ 0 := by
    apply natDegree_cartier_le pp.out.ne_zero
    rw [natDegree_pow, natDegree_one_add, natDegree_X_pow]
    have := pp.out.pos
    omega
  ext j
  by_cases hj : j = 0
  · subst j
    obtain ⟨k, hk⟩ := hp
    rw [coeff_cartier pp.out.ne_zero, zero_add, one_mul, coeff_C_zero]
    have hidx : p - 1 = 2 * ((p-1)/2) := by omega
    exact (congrArg _ hidx).trans (pole_even_coeff _ (by omega))
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd (Nat.pos_of_ne_zero hj)),
        coeff_C, ite_eq_right hj]

private theorem expand_pole :
    expand (ZMod p) p (1+X^2) = (1 + X^2)^p := by
  rw [map_add, map_one, map_pow, expand_X, add_pow_char, one_pow, ← pow_mul,
      ← pow_mul, Nat.mul_comm p 2]

private theorem expand_numerator (a b u v : ℕ) :
    expand (ZMod p) p (X^a * (1-X)^b) * (X^u * (1-X)^v) =
      X^(a*p+u) * (1-X)^(b*p+v) := by
  rw [map_mul, map_pow, map_pow, expand_X, map_sub, map_one, expand_X,
      pow_add, pow_add, pow_mul' X a p, pow_mul' (1-X) b p, sub_pow_char (p := p), one_pow]
  ring

/-- Extract a quotient numerator without any restriction on carries. -/
theorem cartier_decompose (hp : Odd p) {a b u v : ℕ}
    {c : ZMod p} {S : (ZMod p)[X]}
    (hS : (1+X^2)*S = X^(a*p+u) * (1-X)^(b*p+v) - C c) :
    (1+X^2)*cartier p S =
      X^a * (1-X)^b * cartier p (X^u * (1-X)^v * (1+X^2)^(p-1)) -
        C (c * (-1)^((p-1)/2)) := by
  calc
    _ = cartier p (S * expand (ZMod p) p (1+X^2)) := by
      rw [cartier_mul_expand pp.out.ne_zero, mul_comm]
    _ = cartier p (X^u * (1-X)^v * (1+X^2)^(p-1) * expand (ZMod p) p (X^a * (1-X)^b)
          - (1+X^2)^(p-1) * expand (ZMod p) p (C c)) := by
      congr 1
      calc
        _ = ((1+X^2) * S) * (1+X^2)^(p-1) := by
          rw [expand_pole]
          have hpow : (1+X^2 : (ZMod p)[X])^p = (1+X^2)^(p-1) * (1+X^2) := by
            rw [← pow_succ, Nat.sub_add_cancel pp.out.pos]
          rw [hpow]
          ring
        _ = _ := by rw [hS, ← expand_numerator, expand_C]; ring
    _ = _ := by
      rw [cartier_sub pp.out.ne_zero, cartier_mul_expand pp.out.ne_zero,
          cartier_mul_expand pp.out.ne_zero, cartier_pole hp, map_mul]
      ring

/-- The no-carry condition forces the extracted residual polynomial to be linear
or constant, including when one of the two exponents is zero. -/
theorem cartier_low_degree {u v : ℕ} (hn : u+v < p) :
    (cartier p (X^u * (1-X)^v * (1+X^2 : (ZMod p)[X])^(p-1))).natDegree ≤ 1 := by
  apply natDegree_cartier_le pp.out.ne_zero
  have hx : (1-X : (ZMod p)[X]).natDegree ≤ 1 := by
    apply (natDegree_sub_le ..).trans
    simp
  have hg : (X^u * (1-X)^v : (ZMod p)[X]).natDegree ≤ u+v := by
    apply natDegree_mul_le.trans
    rw [natDegree_X_pow, natDegree_pow]
    exact Nat.add_le_add le_rfl ((Nat.mul_le_mul_left v hx).trans (by simp))
  have h := natDegree_mul_le (p := (X^u * (1-X)^v : (ZMod p)[X])) (q := (1+X^2)^(p-1))
  rw [natDegree_pow (1+X^2), natDegree_one_add, natDegree_X_pow] at h
  omega

end Prime

/-- Two degree-at-most-one representatives that agree modulo 1+x² coincide.
The proof only uses the displayed inverse relation, even if 1+x² splits. -/
private theorem quotient_unique {R : Type*} [CommRing R] [IsDomain R]
    {G W L F T : R[X]} {d e : R}
    (hF : (1+X^2)*F = G*W - C d) (hT : (1+X^2)*T = G*L - C e)
    (hw : W.natDegree ≤ 1) (hl : L.natDegree ≤ 1) :
    C e * F = C d * T := by
  have hd : (1+X^2) ∣ C e * W - C d * L := by
    refine ⟨F*L-T*W, ?_⟩
    rw [mul_sub, ← mul_assoc, ← mul_assoc, hF, hT]
    ring
  have hdeg : (1+X^2 : R[X]).natDegree = 2 := by
    rw [natDegree_one_add, natDegree_X_pow]
  have hm := natDegree_mul_le (p := C d) (q := L)
  rw [natDegree_C] at hm
  have hn := natDegree_mul_le (p := C e) (q := W)
  rw [natDegree_C] at hn
  have hs := natDegree_sub_le (C e * W) (C d * L)
  have hW : C e * W = C d * L :=
    sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt hd (by omega))
  have hD : (1+X^2 : R[X]) ≠ 0 := by
    intro he
    rw [he, natDegree_zero] at hdeg
    contradiction
  apply mul_left_cancel₀ hD
  calc
    _ = C e * ((1+X^2)*F) := by ring
    _ = G * (C e * W) - C e * C d := by rw [hF]; ring
    _ = C d * (G*L - C e) := by rw [hW]; ring
    _ = _ := by rw [← hT]; ring

/-- No-carry Cartier identity. The sole input about L,T is that L has degree
at most one and inverts xᵃ(1−x)ᵇ modulo 1+x² with quotient T. -/
theorem cartier_noCarry {p : ℕ} [Fact p.Prime] (hp : Odd p) {a b u v : ℕ}
    (hn : u+v < p) {c : ZMod p} {S L T : (ZMod p)[X]}
    (hS : (1+X^2)*S = X^(a*p+u) * (1-X)^(b*p+v) - C c)
    (hT : (1+X^2)*T = X^a * (1-X)^b * L - 1)
    (hl : L.natDegree ≤ 1) :
    cartier p S = C (c * (-1)^((p-1)/2)) * T := by
  have hT' : (1+X^2)*T = X^a * (1-X)^b * L - C 1 := by rw [map_one, hT]
  simpa only [map_one, one_mul] using
    quotient_unique (cartier_decompose hp hS) hT' (cartier_low_degree hn) hl

/-- The integer lift of 2ᵇ i⁻ᵃ (1−i)⁻ᵇ, reduced to a linear polynomial. -/
def linearLift (a b : ℕ) : ℤ[X] := ((-X)^a * (1+X)^b) %ₘ (1+X^2)

/-- This polynomial is 2ᵇ times the compressed polynomial in the proof. -/
def smallQuotient (a b : ℕ) : ℤ[X] :=
  (X^a * (1-X)^b * linearLift a b - C (2^b)) /ₘ (1+X^2)

private theorem pole_monic : (1+X^2 : ℤ[X]).Monic := by
  rw [add_comm, ← C_1]
  exact monic_X_pow_add_C 1 (by decide)

theorem linearLift_degree (a b : ℕ) : (linearLift a b).natDegree ≤ 1 := by
  have hd : (1+X^2 : ℤ[X]).natDegree = 2 := by rw [natDegree_one_add, natDegree_X_pow]
  have hn : (1+X^2 : ℤ[X]) ≠ 1 := by
    intro h
    rw [h, natDegree_one] at hd
    contradiction
  have h := natDegree_modByMonic_lt ((-X)^a * (1+X)^b) pole_monic hn
  rw [hd] at h
  exact Nat.le_of_lt_succ h

/-- No assumption of a field or modular inverse enters the integer division. -/
theorem smallQuotient_identity (a b : ℕ) :
    (1+X^2) * smallQuotient a b = X^a * (1-X)^b * linearLift a b - C (2^b) := by
  let D : ℤ[X] := 1+X^2
  let A : ℤ[X] := X^a * (1-X)^b
  let M : ℤ[X] := (-X)^a * (1+X)^b
  have hx : D ∣ X*(-X) - 1 := ⟨-1, by dsimp [D]; ring⟩
  have hy : D ∣ (1-X)*(1+X) - 2 := ⟨-1, by dsimp [D]; ring⟩
  obtain ⟨r,hr⟩ := hx.trans (sub_dvd_pow_sub_pow _ _ a)
  obtain ⟨s,hs⟩ := hy.trans (sub_dvd_pow_sub_pow _ _ b)
  rw [mul_pow, one_pow] at hr
  rw [mul_pow] at hs
  have hd : D ∣ A * linearLift a b - C (2^b) := by
    refine ⟨r * ((1-X)^b * (1+X)^b) + s - A * (M /ₘ D), ?_⟩
    calc
      _ = (X^a * (-X)^a - 1) * ((1-X)^b * (1+X)^b)
              + ((1-X)^b * (1+X)^b - 2^b) - D * (A * (M /ₘ D)) := by
        change A * (M %ₘ D) - C (2^b) = _
        rw [modByMonic_eq_sub_mul_div, _root_.map_pow, _root_.map_ofNat]
        dsimp [A, M]
        ring
      _ = _ := by rw [hr, hs]; ring
  have hz := (modByMonic_eq_zero_iff_dvd pole_monic).mpr hd
  have h := modByMonic_add_div (A * linearLift a b - C (2^b)) D
  rw [hz, zero_add] at h
  exact h

/-- A statement about integer coefficients with the inverse constructed in ℤ[X]. -/
theorem integer_selector {p : ℕ} [pp : Fact p.Prime] (hp : Odd p)
    {a b u v : ℕ} (hn : u+v < p) {c : ℤ} {S : ℤ[X]}
    (hS : (1+X^2)*S = X^(a*p+u) * (1-X)^(b*p+v) - C c) (j : ℕ) :
    (2 : ZMod p)^b * (S.coeff ((j+1)*p-1) : ZMod p) =
      ((c : ZMod p) * (-1)^((p-1)/2)) * ((smallQuotient a b).coeff j : ZMod p) := by
  have hs := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hS
  have ht := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) (smallQuotient_identity a b)
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_one, Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom,
      Int.cast_pow, Int.cast_ofNat] at hs ht
  have hl : ((linearLift a b).map (Int.castRingHom (ZMod p))).natDegree ≤ 1 :=
    natDegree_map_le.trans (linearLift_degree a b)
  have he := quotient_unique (cartier_decompose hp hs) ht (cartier_low_degree hn) hl
  have hj := congrArg (fun F : (ZMod p)[X] => F.coeff j) he
  simpa only [coeff_C_mul, coeff_cartier pp.out.ne_zero, coeff_map, Int.coe_castRingHom] using hj

section Reduction

variable {p : ℕ}

/-- A common integer presentation in ℚ and in the residue field.
The good denominator condition is part of the witness. -/
private def Reduces (x : ℚ) (r : ZMod p) : Prop :=
  ∃ a b : ℤ, (b : ZMod p) ≠ 0 ∧ x*b = a ∧ r*b = a

variable [pp : Fact p.Prime]

private theorem Reduces.add {x y : ℚ} {r s : ZMod p}
    (h : Reduces x r) (g : Reduces y s) : Reduces (x+y) (r+s) := by
  obtain ⟨a,b,hb,hx,hr⟩ := h
  obtain ⟨c,d,hd,hy,hs⟩ := g
  refine ⟨a*d+c*b,b*d,?_,?_,?_⟩
  · rw [Int.cast_mul]
    exact mul_ne_zero hb hd
  · simp only [Int.cast_add, Int.cast_mul]
    rw [← hx, ← hy]
    ring
  · simp only [Int.cast_add, Int.cast_mul]
    rw [← hr, ← hs]
    ring

private theorem Reduces.mul {x y : ℚ} {r s : ZMod p}
    (h : Reduces x r) (g : Reduces y s) : Reduces (x*y) (r*s) := by
  obtain ⟨a,b,hb,hx,hr⟩ := h
  obtain ⟨c,d,hd,hy,hs⟩ := g
  refine ⟨a*c,b*d,?_,?_,?_⟩
  · rw [Int.cast_mul]
    exact mul_ne_zero hb hd
  · simp only [Int.cast_mul]
    rw [← hx, ← hy]
    ring
  · simp only [Int.cast_mul]
    rw [← hr, ← hs]
    ring

private theorem reduces_div (a b : ℤ) (hb : (b : ZMod p) ≠ 0) :
    Reduces ((a : ℚ)/b) ((a : ZMod p)/(b : ZMod p)) := by
  refine ⟨a,b,hb,div_mul_cancel₀ _ ?_,div_mul_cancel₀ _ hb⟩
  exact Int.cast_ne_zero.mpr (fun h => hb (by rw [h, Int.cast_zero]))

private theorem reduced_num_ne_zero (x : ℚ) (hd : p ∣ x.den) :
    (x.num : ZMod p) ≠ 0 := by
  intro h
  have hn := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have hh := Nat.dvd_gcd hn hd
  rw [x.reduced.gcd_eq_one] at hh
  exact pp.out.not_dvd_one hh

/-- The numerator criterion for a rational with a good reduction. -/
private theorem Reduces.numerator {x : ℚ} {r : ZMod p} (h : Reduces x r) :
    (p : ℤ) ∣ x.num ↔ r = 0 := by
  obtain ⟨a,b,hb,hx,hr⟩ := h
  have hm : x.num*b = a*(x.den : ℤ) := by
    apply Rat.intCast_injective
    rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, ← Rat.mul_den_eq_num, ← hx]
    ring
  have hmod := congrArg (Int.castRingHom (ZMod p)) hm
  simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast] at hmod
  have hz : (x.num : ZMod p) = r * x.den := by
    apply mul_right_cancel₀ hb
    rw [hmod, ← hr]
    ring
  have hd : (x.den : ZMod p) ≠ 0 := by
    intro hzero
    exact reduced_num_ne_zero x ((ZMod.natCast_eq_zero_iff _ _).mp hzero)
      (by rw [hz, hzero, mul_zero])
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hz, mul_eq_zero, or_iff_left hd]

/-- For p times a rational with a good reduction, detect p in the original denominator. -/
private theorem Reduces.denominator {x : ℚ} {r : ZMod p}
    (h : Reduces ((p : ℚ)*x) r) : p ∣ x.den ↔ r ≠ 0 := by
  obtain ⟨a,b,hb,hx,hr⟩ := h
  have hm : (p : ℤ)*x.num*b = a*(x.den : ℤ) := by
    apply Rat.intCast_injective
    simp only [Int.cast_mul, Int.cast_natCast]
    rw [← Rat.mul_den_eq_num, ← hx]
    ring
  constructor
  · intro hd hz
    have hn := reduced_num_ne_zero x hd
    obtain ⟨k,hk⟩ := hd
    have he : x.num*b = a*(k : ℤ) := by
      apply mul_left_cancel₀ (show (p : ℤ) ≠ 0 from Nat.cast_ne_zero.mpr pp.out.ne_zero)
      rw [← mul_assoc, hm, hk, Nat.cast_mul]
      ring
    have hmod := congrArg (Int.castRingHom (ZMod p)) he
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast] at hmod
    rw [← hr, hz, zero_mul, zero_mul] at hmod
    exact mul_ne_zero hn hb hmod
  · intro hn
    by_contra hd
    have hd' : (x.den : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hd
    have hmod := congrArg (Int.castRingHom (ZMod p)) hm
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, zero_mul] at hmod
    rw [← hr] at hmod
    exact mul_ne_zero (mul_ne_zero hn hb) hd' hmod.symm

/-- Integrate a list of integer coefficients on [0,1]. -/
def coefficientIntegral (L : ℕ) (s : ℕ → ℤ) : ℚ :=
  ∑ k ∈ Finset.range L, (s k : ℚ) / ((k : ℚ) + 1)

/-- The same expression at a prime, used only up to length p−1. -/
private def modSum (p L : ℕ) [Fact p.Prime] (s : ℕ → ℤ) : ZMod p :=
  ∑ k ∈ Finset.range L, (s k : ZMod p) / ((k : ZMod p) + 1)

private theorem reduces_zero : Reduces 0 (0 : ZMod p) :=
  ⟨0,1,by simp,by simp,by simp⟩

private theorem reduces_term (a : ℤ) (j : ℕ) (hj : j+1 < p) :
    Reduces ((a : ℚ) / ((j : ℚ)+1)) ((a : ZMod p) / ((j : ZMod p)+1)) := by
  have hb : (((j+1 : ℕ) : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) hj
  simpa only [Int.cast_natCast, Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_one] using reduces_div a _ hb

private theorem reduces_integral {L : ℕ} (hL : L < p) (s : ℕ → ℤ) :
    Reduces (coefficientIntegral L s) (modSum p L s) := by
  induction L with
  | zero =>
    simpa only [coefficientIntegral, modSum, Finset.sum_range_zero] using
      (reduces_zero (p:=p))
  | succ L ih =>
    unfold coefficientIntegral modSum
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (ih (by omega)).add (reduces_term _ _ hL)

/-- Multiplication by p kills the unselected terms, and yields an integral
of length floor(L/p) when L is strictly less than p². -/
private theorem reduces_scaled_integral {L : ℕ} (hL : L < p*p) (s : ℕ → ℤ) :
    Reduces ((p : ℚ) * coefficientIntegral L s)
      (modSum p (L/p) (fun j => s ((j+1)*p-1))) := by
  induction L with
  | zero =>
    simpa only [coefficientIntegral, modSum, Finset.sum_range_zero, Nat.zero_div, mul_zero]
      using (reduces_zero (p:=p))
  | succ L ih =>
    have hi := ih (by omega)
    unfold coefficientIntegral modSum at hi ⊢
    rw [Finset.sum_range_succ, mul_add, Nat.succ_div]
    by_cases hd : p ∣ L+1
    · rw [ite_eq_left hd, Finset.sum_range_succ]
      apply hi.add
      have hm : (L/p+1)*p = L+1 := by
        simpa only [Nat.succ_div, ite_eq_left hd] using Nat.div_mul_cancel hd
      have hj : L/p+1 < p := by
        simpa only [Nat.succ_div, ite_eq_left hd] using
          (Nat.div_lt_iff_lt_mul pp.out.pos).mpr hL
      have hq : (L : ℚ)+1 = (((L/p : ℕ) : ℚ)+1)*p := by exact_mod_cast hm.symm
      dsimp only
      rw [hm, Nat.add_sub_cancel, hq, div_mul_eq_div_div,
          mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr pp.out.ne_zero)]
      exact reduces_term _ _ hj
    · rw [ite_eq_right hd, add_zero]
      have hb : (((L+1 : ℕ) : ℤ) : ZMod p) ≠ 0 := by
        rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
        exact hd
      have hlast : Reduces ((p : ℚ)*((s L : ℚ) / ((L : ℚ)+1))) (0 : ZMod p) := by
        simpa only [Int.cast_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_one,
          ZMod.natCast_self, zero_mul, zero_div, mul_div_assoc] using
            reduces_div ((p : ℤ) * s L) _ hb
      simpa only [add_zero] using hi.add hlast

end Reduction

/-- The rational approximant, with L slots for the integrated coefficients. -/
def fraction (L : ℕ) (s : ℕ → ℤ) (c : ℤ) : ℚ :=
  -4 * coefficientIntegral L s / (c : ℚ)

/-- The integral of the compressed polynomial, including the factor 2⁻ᵇ. -/
def compressedIntegral (a b : ℕ) : ℚ :=
  coefficientIntegral (a+b) (smallQuotient a b).coeff / (2:ℚ)^b

section Survival

variable {p : ℕ} [pp : Fact p.Prime]

private theorem two_ne_zero_mod (hp : Odd p) : (2 : ZMod p) ≠ 0 := by
  obtain ⟨k,hk⟩ := hp
  have := pp.out.two_le
  have h : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h' : ((2:ℕ) : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp h
  simpa only [Nat.cast_ofNat] using h'

private theorem reduces_compressed (hp : Odd p) {a b : ℕ} (hk : a+b < p) :
    Reduces (compressedIntegral a b)
      (modSum p (a+b) (smallQuotient a b).coeff / (2 : ZMod p)^b) := by
  have hb : (((2:ℤ)^b : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_pow, Int.cast_ofNat]
    exact pow_ne_zero _ (two_ne_zero_mod hp)
  have h := (reduces_div 1 _ hb).mul (reduces_integral hk (smallQuotient a b).coeff)
  simpa only [compressedIntegral, Int.cast_one, Int.cast_pow, Int.cast_ofNat, one_div,
    inv_mul_eq_div] using h

private theorem reduces_fraction {L : ℕ} (hL : L < p*p) (s : ℕ → ℤ)
    {c : ℤ} (hc : (c : ZMod p) ≠ 0) :
    Reduces ((p:ℚ) * fraction L s c)
      ((-4 / (c : ZMod p)) * modSum p (L/p) (fun j => s ((j+1)*p-1))) := by
  have h := (reduces_div (-4) _ hc).mul (reduces_scaled_integral hL s)
  simp only [Int.cast_neg, Int.cast_ofNat] at h
  have hq : (p:ℚ) * fraction L s c =
      (-4 / (c:ℚ)) * ((p:ℚ) * coefficientIntegral L s) := by
    unfold fraction
    ring
  rw [hq]
  exact h

private theorem modSum_selected (hp : Odd p) {a b u v : ℕ}
    (hn : u+v < p) {c : ℤ} {S : ℤ[X]}
    (hS : (1+X^2)*S = X^(a*p+u) * (1-X)^(b*p+v) - C c) :
    modSum p (a+b) (fun j => S.coeff ((j+1)*p-1)) =
      ((c : ZMod p) * (-1)^((p-1)/2)) *
        (modSum p (a+b) (smallQuotient a b).coeff / (2:ZMod p)^b) := by
  rw [← mul_div_assoc]
  apply (eq_div_iff (pow_ne_zero _ (two_ne_zero_mod hp))).mpr
  unfold modSum
  rw [mul_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  dsimp only
  rw [← mul_div_assoc, ← mul_div_assoc, integer_selector hp hn hS j]

private theorem denominator_aux (hp : Odd p) {a b u v : ℕ}
    (hn : u+v < p) (hN : a*p+u + (b*p+v) < p*p)
    {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) {S : ℤ[X]}
    (hS : (1+X^2)*S = X^(a*p+u) * (1-X)^(b*p+v) - C c) :
    p ∣ (fraction (a*p+u + (b*p+v)) S.coeff c).den ↔
      ¬ (p : ℤ) ∣ (compressedIntegral a b).num := by
  have hdiv : (a*p+u + (b*p+v))/p = a+b := by
    rw [show a*p+u + (b*p+v) = (a+b)*p+(u+v) by ring]
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.succ_mul]
      omega
  have hk : a+b < p := by
    rw [← hdiv]
    exact (Nat.div_lt_iff_lt_mul pp.out.pos).mpr hN
  have hcz : (c : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2^2 by ring]
    exact pow_ne_zero _ (two_ne_zero_mod hp)
  have he : (-4 / (c : ZMod p)) ≠ 0 := div_ne_zero (neg_ne_zero.mpr h4) hcz
  have hf : ((c : ZMod p) * (-1)^((p-1)/2)) ≠ 0 :=
    mul_ne_zero hcz (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  rw [(reduces_fraction hN S.coeff hcz).denominator, (reduces_compressed hp hk).numerator,
      hdiv, modSum_selected hp hn hS]
  rw [ne_eq, mul_eq_zero, or_iff_right he, mul_eq_zero, or_iff_right hf]

/-- Exact survival criterion for a prime above the square root, with no base-p carry.
The approximant and the comparison integral are rationals in lowest terms. -/
theorem denominator_iff (hp : Odd p) {A B : ℕ}
    (hn : A%p + B%p < p) (hN : A+B < p*p)
    {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) {S : ℤ[X]}
    (hS : (1+X^2)*S = X^A * (1-X)^B - C c) :
    p ∣ (fraction (A+B) S.coeff c).den ↔
      ¬ (p : ℤ) ∣ (compressedIntegral (A/p) (B/p)).num := by
  have h := denominator_aux hp (a:=A/p) (b:=B/p) hn
    (by simpa only [Nat.div_add_mod'] using hN) hc (S:=S)
    (by simpa only [Nat.div_add_mod'] using hS)
  simpa only [Nat.div_add_mod'] using h

end Survival

/-- The original approximant written with the integer polynomial identity, explicit
coefficient sum, and explicit scale. No condition on the size of n relative to m. -/
theorem denominator_four {p : ℕ} [Fact p.Prime] (hp : Odd p) {n m : ℕ}
    (hn : (4*n)%p + (4*m)%p < p) (hN : 4*n+4*m < p*p)
    (S : ℤ[X]) (hS : X^(4*n) * (1-X)^(4*m) = (1+X^2)*S + C ((-4:ℤ)^m)) :
    p ∣ (-4 * (∑ k ∈ Finset.range (4*n+4*m), (S.coeff k : ℚ) / ((k : ℚ)+1)) /
        (↑((-4:ℤ)^m) : ℚ)).den ↔
      ¬ (p : ℤ) ∣ (compressedIntegral (4*n/p) (4*m/p)).num := by
  have hc : ¬ (p : ℤ) ∣ (-4:ℤ)^m := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_pow, Int.cast_neg, Int.cast_ofNat]
    apply pow_ne_zero
    apply neg_ne_zero.mpr
    rw [show (4:ZMod p) = 2^2 by ring]
    exact pow_ne_zero _ (two_ne_zero_mod hp)
  exact denominator_iff hp hn hN hc (eq_sub_iff_add_eq.mpr hS.symm)

/-- All no-carry primes in the same floor-quotient interval use the same pair
of small exponents. In fact neither primality nor a square-root bound is needed. -/
theorem noCarry_pair_unique {A B p q : ℕ}
    (hp : A%p + B%p < p) (hq : A%q + B%q < q)
    (hs : (A+B)/p = (A+B)/q) : A/p = A/q ∧ B/p = B/q := by
  rw [Nat.add_div_eq_of_add_mod_lt hp, Nat.add_div_eq_of_add_mod_lt hq] at hs
  rcases le_total p q with h|h
  · have ha := Nat.div_le_div_left (a:=A) h (by omega)
    have hb := Nat.div_le_div_left (a:=B) h (by omega)
    omega
  · have ha := Nat.div_le_div_left (a:=A) h (by omega)
    have hb := Nat.div_le_div_left (a:=B) h (by omega)
    omega

end

end PiIntegral
