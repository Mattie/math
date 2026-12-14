module

public import Good

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p n M : ℕ} [Fact p.Prime] {r s : ℝ}

theorem quotient_self (g : (PadicComplex p)[X]) :
    quotientJet g g = PowerSeries.C g := by
  unfold quotientJet
  rw [jet_self, mul_assoc, PowerSeries.mul_invOfUnit, mul_one]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, unitJet_zero]; rfl

theorem quotient_derived {g : (PadicComplex p)[X]} (hg : g ≠ 0) (h : (PadicComplex p)[X]) :
    PowerSeries.derivative (quotientJet g h) =
      PowerSeries.invOfUnit (unitJet g) 1 *
        (PowerSeries.invOfUnit (unitJet g) 1 * jet g (pairW g h)) := by
  rw [quotient_deriv hg, ← mul_assoc, ← mul_assoc, ← sq, ← mul_pow,
    PowerSeries.invOfUnit_mul, one_pow, one_mul]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, unitJet_zero]; rfl

/-- Taylor minor estimate, by induction on the number of columns.
All row lists are allowed, including repeated orders and gaps. -/
theorem poly_claim (hr : 0 < r) (M : ℕ) (f : Fin n → (PadicComplex p)[X]) :
    PolyClaim r M f := by
  induction n with
  | zero =>
    intro J _
    simp [initial, tri, gn_one]
  | succ n ih =>
    let g := f 0
    by_cases hg : g = 0
    · intro J _
      have hz : Matrix.det (Matrix.of fun i j => hasseDeriv (J i) (f j)) = 0 := by
        apply Matrix.det_eq_zero_of_column_eq_zero 0
        intro i
        simp [show f 0 = 0 from hg]
      rw [hz, gn_zero, zero_mul]
      exact mul_nonneg (by positivity) (gn_nonneg hr _)
    let s := r / gn r g
    have hp := gn_pos hr hg
    have hs : 0 < s := div_pos hr hp
    have he : gn r g * s = r := mul_div_cancel₀ _ hp.ne'
    let G := unitJet g
    let I := PowerSeries.invOfUnit G 1
    let q := fun j => quotientJet g (f j)
    let w := fun j : Fin n => pairW g (f j.succ)
    have hI : ∀ i, jw r s I i ≤ 1 := jw_inv hr hs G (jw_unit hr hg he)
    have h0 : PowerSeries.coeff 0 I = 1 := by simp [I, PowerSeries.coeff_invOfUnit]
    have hq : tailDer q = fun j => I * (I * jet g (w j)) := by
      funext j
      exact quotient_derived hg _
    have hd : Good r s M (tailDer q) := by
      rw [hq]
      exact ((((good_jet hr he w).mpr (ih w)).multiply hr hs I h0 hI).multiply hr hs I h0 hI)
    have hq0 : q 0 = PowerSeries.C g := quotient_self g
    apply (good_jet hr he f).mp
    rw [show (fun j => jet g (f j)) = (fun j => G * q j) from funext fun j => jet_factor g _]
    exact (hd.step hr hs hq0).multiply hr hs G (unitJet_zero g) (jw_unit hr hg he)

#print axioms poly_claim
end Multiplicity
