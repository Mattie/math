module

public import GateOrbit

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass
namespace FibFrame.Gates
open Packed

theorem shift_sign {m : Mode} {r : ℕ} (hr : allowed m r) :
    0 < shift m r ↔ m.positive = true := by
  cases hp : m.positive
  · simp [shift,hp]
  · simpa [shift,hp] using (turn_pos hr hp).1

theorem recover_mode {m m' : Mode} (hp : m.positive = m'.positive)
    (hm : primary m = primary m') : m = m' := by
  cases m <;> cases m' <;> first | rfl | contradiction

theorem recover {m m' : Mode} {r r' : ℕ} (hr : allowed m r) (hr' : allowed m' r')
    (ht : shift m r = shift m' r') (hc : cell m r = cell m' r') : m = m' ∧ r = r' := by
  have hp : m.positive = m'.positive := by
    rw [Bool.eq_iff_iff,← shift_sign hr,← shift_sign hr', ht]
  have hm := recover_mode hp (congrArg Prod.fst hc)
  subst m'
  have h := level hr
  rw [hc,ht,level hr'] at h
  split at h <;> exact ⟨rfl, by omega⟩

theorem common_root {m m' : Mode} {r r' : ℕ} (hr : allowed m r) (hr' : allowed m' r')
    {K : Type*} [CommRing K] [IsDomain K] {f : GoldenField[X] →+* K}
    (h : f (G m r) = 0) (h' : f (G m' r') = 0) : m = m' ∧ r = r' := by
  obtain ⟨hs,hb⟩ := singular_unique (window_cell hr) (window_cell hr') f
    ((shifted_base hr f).mp h) ((shifted_base hr' f).mp h')
  exact recover hr hr' (neg_injective hs) hb

theorem gate_coprime {m m' : Mode} {r r' : ℕ} (hr : allowed m r) (hr' : allowed m' r')
    (hne : m ≠ m' ∨ r ≠ r') : IsCoprime (G m r) (G m' r') := by
  apply (isCoprime_iff_aeval_ne_zero _ _).mpr
  intro K _ _ _ x
  by_contra! h
  have he := common_root hr hr' (f := (aeval (R := GoldenField) x).toRingHom) h.1 h.2
  exact hne.elim (fun hh => hh he.1) (fun hh => hh he.2)

theorem G_monic (m : Mode) (r : ℕ) : (G m r).Monic := (monic m r).map goldenOrderIncl
theorem degree_G (m : Mode) (r : ℕ) : (G m r).natDegree = degree m r :=
  (natDegree_map_eq_of_injective incl_injective _).trans (natDegree_poly m r)

theorem G_separable (m : Mode) (r : ℕ) : (G m r).Separable := by
  have hd := map_dvd inclPoly (form_dvd (cut m r) (step m r) (coeff m r))
  rw [map_sub,map_pow,incl_X,incl_C] at hd
  refine (separable_X_pow_sub_C _ ?_ ?_).of_dvd hd
  · have hp := (steps m r).1
    split <;> positivity
  · exact (((coeff_unit m r).pow _).map goldenOrderIncl).ne_zero

theorem G_at_zero (m : Mode) (r : ℕ) : (G m r).eval 0 ≠ 0 := by
  change (Polynomial.map goldenOrderIncl (poly m r)).eval 0 ≠ 0
  rw [eval_map,← map_zero goldenOrderIncl,eval₂_at_apply,map_zero]
  exact ((unit_zero m r).map goldenOrderIncl).ne_zero

theorem G_coprime_X (m : Mode) (r : ℕ) : IsCoprime (G m r) X := by
  simpa only [C_0, sub_zero] using
    (isCoprime_X_sub_C_of_eval_ne_zero (G_at_zero m r)).symm

theorem sample_separated {m : Mode} {r : ℕ} (hr : allowed m r) (n : ℕ)
    (hn : r < (2*n)*m.slope) : (G m r).eval (goldenX n) ≠ 0 := by
  intro hz
  have h := gate_power hr (f := evalRingHom (goldenX n)) hz
  simp only [coe_evalRingHom,eval_X,eval_C] at h
  change (τ^n)^48 = _ at h
  rw [← pow_mul,← zpow_natCast τ] at h
  have he := τ_inj h
  have hl := level hr
  have he' : (depth (cell m r):ℤ) - 48*shift m r = -(48*n:ℤ) := by omega
  rw [he',neg_mul,mul_assoc] at hl
  have ht : (r:ℤ) < 2*n*(m.slope:ℤ) := by exact_mod_cast hn
  split at hl <;> nlinarith

end FibFrame.Gates
