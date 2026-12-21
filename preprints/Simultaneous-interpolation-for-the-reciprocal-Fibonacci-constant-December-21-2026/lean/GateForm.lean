module

public import Gates

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates
open Packed

theorem steps (m : Mode) (r : ℕ) : 0 < step m r ∧ step m r * divisor m r = 2 * m.slope ∧
    0 < degree m r ∧ degree m r ≤ 16 ∧ 48 % step m r = 0 ∧
    (minus m r = true → Even (48 / step m r)) := by
  cases m <;> simp [degree,step,divisor,split,minus,cut,Mode.slope] <;> (try split_ifs) <;>
    norm_num [even_iff_two_dvd]; omega

theorem divisor_dvd {m : Mode} {r : ℕ} (hr : allowed m r) : divisor m r ∣ r := by
  cases m <;> simp [allowed,divisor,split,cut,Mode.slope] at hr ⊢ <;> (try split_ifs) <;> omega

theorem form_degree {R : Type*} [CommRing R] [Nontrivial R] (c : Bool) (e : ℕ) (z : R)
    (he : 0 < e) :
    (form c e z).Monic ∧ (form c e z).natDegree = if c then 2*e else e := by
  cases c
  · exact ⟨monic_X_pow_sub_C z he.ne', natDegree_X_pow_sub_C _⟩
  · have ha : (C z*X^e+C (z^2)).natDegree < (X^(2*e) : R[X]).natDegree := by
      rw [natDegree_X_pow]
      refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · apply (natDegree_C_mul_le _ _).trans_lt
        rw [natDegree_X_pow]
        omega
      · rw [natDegree_C]; omega
    have hd : (C z*X^e+C (z^2)).degree < (X^(2*e) : R[X]).degree := by
      rw [degree_X_pow]
      apply lt_of_le_of_lt degree_le_natDegree
      rw [natDegree_X_pow] at ha
      exact WithBot.coe_lt_coe.mpr ha
    simp only [form,ite_true,add_assoc]
    exact ⟨(monic_X_pow _).add_of_left hd,natDegree_add_eq_left_of_natDegree_lt ha |>.trans
      (natDegree_X_pow _)⟩

theorem monic (m : Mode) (r : ℕ) : (poly m r).Monic :=
  (form_degree _ _ _ (steps m r).1).1

theorem natDegree_poly (m : Mode) (r : ℕ) : (poly m r).natDegree = degree m r :=
  (form_degree _ _ _ (steps m r).1).2

theorem unit_zero (m : Mode) (r : ℕ) : IsUnit ((poly m r).eval 0) := by
  have h := (steps m r).1
  have h₂ : 0 < 2 * step m r := by omega
  unfold poly form
  split
  · simpa [zero_pow h.ne',zero_pow h₂.ne'] using (coeff_unit m r).pow 2
  · simpa [zero_pow h.ne'] using (coeff_unit m r).neg

theorem degree_pos (m : Mode) (r : ℕ) : 0 < (poly m r).natDegree :=
  (natDegree_poly m r).symm ▸ (steps m r).2.2.1

end FibFrame.Gates
