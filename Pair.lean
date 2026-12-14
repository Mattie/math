module

public import JetNorm
public import Minor

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p : ℕ} [Fact p.Prime] {R s : ℝ} {g : (PadicComplex p)[X]}

theorem jw_center (hr : 0 < R) (hs : 0 < s) (hg : g ≠ 0)
    (he : gn R g * s = R) (h : (PadicComplex p)[X]) (i : ℕ) :
    jw R s (quotientJet g h - PowerSeries.C h) i ≤ i * s * gn R (pairW g h) := by
  cases i with
  | zero =>
    have h0 := congrArg PowerSeries.constantCoeff (jet_factor g h)
    rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, unitJet_zero, jet_coeff,
      pow_zero, hasseDeriv_zero', one_mul, one_mul] at h0
    rw [jw, map_sub, ← h0]
    simp [gn_zero]
  | succ i =>
    let a : PadicComplex p := ↑(i+1 : ℕ)
    have ha : 0 < ‖a‖ := norm_pos_iff.mpr (by unfold a; exact_mod_cast Nat.succ_ne_zero i)
    have hder := jw_deriv hr hs hg he h i
    have hc : (↑i + 1 : (PadicComplex p)[X]) = Polynomial.C a := by
      simp [a]
    rw [jw, PowerSeries.coeff_derivative, hc, gn_mul hr, gn_C] at hder
    rw [jw, map_sub, PowerSeries.coeff_C, ite_eq_right (by omega), sub_zero, pow_succ]
    calc
      _ = ‖a‖⁻¹ * s * (gn R (PowerSeries.coeff (i+1) (quotientJet g h)) * ‖a‖ * s^i) := by
        rw [show ∀ x : ℝ, ‖a‖⁻¹ * s * (x * ‖a‖ * s^i) = x * (s^i*s) from
          fun x => by
            calc
              _ = (‖a‖⁻¹ * ‖a‖) * (x * (s^i*s)) := by ring
              _ = _ := by rw [inv_mul_cancel₀ ha.ne', one_mul]]
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (inverse_norm_nat p (Nat.succ_pos i)) hs.le)
        hder (mul_nonneg (mul_nonneg (gn_nonneg hr _) ha.le) (pow_nonneg hs.le _))
        (by positivity)

theorem cross_bound (hr : 0 < R) (hg : g ≠ 0) (h : (PadicComplex p)[X]) (i : ℕ) :
    gn R (g * hasseDeriv i h - h * hasseDeriv i g) * R^i ≤
      i * R * gn R (pairW g h) := by
  let s := R / gn R g
  have hp := gn_pos hr hg
  have hs : 0 < s := div_pos hr hp
  have he : gn R g * s = R := mul_div_cancel₀ _ hp.ne'
  let Z := quotientJet g h - PowerSeries.C h
  have hw := gn_nonneg hr (pairW g h)
  have hz : ∀ j ≤ i, jw R s Z j ≤ i * s * gn R (pairW g h) := by
    intro j hj
    apply (jw_center hr hs hg he h j).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hj) hs.le) hw
  have hprod := jw_prod hr hs (unitJet g) Z i zero_le_one (by positivity)
    (fun j _ => jw_unit hr hg he j) hz
  rw [one_mul] at hprod
  have hid : PowerSeries.C g * (unitJet g * Z) =
      PowerSeries.C g * jet g h - PowerSeries.C h * jet g g := by
    unfold Z
    rw [jet_factor g h, jet_self]
    ring
  have hc := congrArg (PowerSeries.coeff i) hid
  rw [PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    jet_coeff, jet_coeff] at hc
  have h1 : g^i * (g * hasseDeriv i h - h * hasseDeriv i g) =
      g * PowerSeries.coeff i (unitJet g * Z) := by rw [hc]; ring
  calc
    _ = gn R (g^i * (g * hasseDeriv i h - h * hasseDeriv i g)) * s^i := by
      rw [gn_mul hr, gn_pow hr, mul_comm ((gn R g)^i), mul_assoc, ← mul_pow, he]
    _ = gn R g * jw R s (unitJet g * Z) i := by rw [h1, gn_mul hr, mul_assoc]; rfl
    _ ≤ gn R g * (i * s * gn R (pairW g h)) := mul_le_mul_of_nonneg_left hprod hp.le
    _ = _ := by rw [← mul_assoc, mul_left_comm, he]

theorem gn_sub (hr : 0 < R) (u v : (PadicComplex p)[X]) :
    gn R (u - v) ≤ max (gn R u) (gn R v) := by
  rw [sub_eq_add_neg]
  exact (gn_add_le hr u (-v)).trans (by rw [gn_neg])

/-- Divided derivatives, before specialization at the origin. -/
theorem pair_hasse (hr : 0 < R) (g h : (PadicComplex p)[X]) (i j : ℕ) :
    gn R (hasseDeriv i g * hasseDeriv j h - hasseDeriv j g * hasseDeriv i h) * R^(i+j)
      ≤ ((i:ℝ)+j) * R * gn R (pairW g h) := by
  have hw := gn_nonneg hr (pairW g h)
  by_cases hg : g = 0
  · subst g; simp only [map_zero, zero_mul, sub_zero, gn_zero]; positivity
  have hp := gn_pos hr hg
  let D := fun k => g * hasseDeriv k h - h * hasseDeriv k g
  have term (a b : ℕ) :
      gn R (hasseDeriv a g * D b) * R^(a+b) ≤ gn R g * (b * R * gn R (pairW g h)) := by
    rw [gn_mul hr, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (gn_hasse hr g a) (cross_bound hr hg h b)
      (mul_nonneg (gn_nonneg hr _) (pow_nonneg hr.le _)) hp.le
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc, ← gn_mul hr,
    show g * (hasseDeriv i g * hasseDeriv j h - hasseDeriv j g * hasseDeriv i h) =
      hasseDeriv i g * D j - hasseDeriv j g * D i by unfold D; ring]
  refine (mul_le_mul_of_nonneg_right (gn_sub hr _ _) (pow_nonneg hr.le _)).trans ?_
  rw [max_mul_of_nonneg _ _ (pow_nonneg hr.le _)]
  apply max_le
  · apply (term i j).trans
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  · rw [Nat.add_comm]
    apply (term j i).trans
    gcongr
    exact le_add_of_nonneg_right (by positivity)

theorem gn_X {K : Type*} [NormedField K] (R : ℝ) :
    gn R (X : K[X]) = R := by
  rw [gn, ← monomial_one_one_eq_X, gaussNorm_monomial, pow_one]
  change ‖(1:K)‖ * R = R
  simp

/-- Equation (9) for every pair of coefficient rows, without choosing a pivot. -/
theorem pair_minor (hr : 0 < R) (g h : (PadicComplex p)[X]) (i j : ℕ) :
    ‖g.coeff i * h.coeff j - g.coeff j * h.coeff i‖ * R^(i+j) ≤
      ((i:ℝ)+j) * gn R (X * pairW g h) := by
  have h0 := gn_coeff_zero_le hr
    (hasseDeriv i g * hasseDeriv j h - hasseDeriv j g * hasseDeriv i h)
  have c0 (a b : (PadicComplex p)[X]) : (a*b).coeff 0 = a.coeff 0 * b.coeff 0 :=
    map_mul Polynomial.constantCoeff a b
  simp only [coeff_sub, c0, hasseDeriv_coeff, zero_add,
    Nat.choose_self, Nat.cast_one, one_mul] at h0
  rw [gn_mul hr, gn_X, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h0 (pow_nonneg hr.le _)).trans (pair_hasse hr g h i j)

#print axioms pair_minor
end Multiplicity
