module

public import JetTrunc

@[expose] public section

open Polynomial
open scoped PowerSeries

namespace Thin

variable {K : Type*} [Field K]

noncomputable def twoJetResidual (q : K) (a b c d p p' : K[X]) : K[X] :=
  c+d*p-(a+b*p)*p'.comp (C q * X)

theorem twoJetResidual_det (q : K) (a b c d p p' : K[X]) :
    (a+b*p)*(d-b*p'.comp (C q*X)) =
      (a*d-b*c)+b*twoJetResidual q a b c d p p' := by
  unfold twoJetResidual
  ring

theorem trunc_diff_dvd (w : K⟦X⟧) {j k : ℕ} (hjk : j ≤ k) :
    X^j ∣ w.trunc k-w.trunc j := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [coeff_sub, PowerSeries.coeff_trunc, PowerSeries.coeff_trunc,
    ite_eq_left (hi.trans_le hjk), ite_eq_left hi, sub_self]

/-- The successor truncation can be shorter by the determinant order.
This is the algebraic cancellation behind the least-term estimates. -/
theorem shorter_projective_jet (q : K) {a b c d : K[X]} (w : K⟦X⟧)
    {D j k : ℕ} (hDj : D ≤ k) (hjk : j ≤ k) (hcount : k ≤ D+j)
    (hdet : X^D ∣ a*d-b*c) (hb : b.coeff 0 = 0) (hd : d.coeff 0 ≠ 0)
    (hw : (c : K⟦X⟧) + (d : K⟦X⟧)*w -
      ((a : K⟦X⟧) + (b : K⟦X⟧)*w)*PowerSeries.rescale q w = 0) :
    X^k ∣ twoJetResidual q a b c d (w.trunc k) (w.trunc j) := by
  let p := w.trunc k
  let p' := w.trunc j
  let r := twoJetResidual q a b c d p p
  have hr : X^k ∣ r := trunc_jetResidual_of_formal q a b c d w k hw
  have hprod : X^D ∣ (a+b*p)*(d-b*p.comp (C q * X)) := by
    rw [twoJetResidual_det]
    exact dvd_add hdet (((pow_dvd_pow (X : K[X]) hDj).trans hr).mul_left b)
  have hx : IsCoprime (X : K[X]) (d-b*p.comp (C q * X)) := by
    have hval : (d-b*p.comp (C q * X)).eval 0 ≠ 0 := by
      simp only [eval_sub, eval_mul, ← coeff_zero_eq_eval_zero, hb, zero_mul, sub_zero]
      exact hd
    simpa only [C_0, sub_zero] using isCoprime_X_sub_C_of_eval_ne_zero hval
  have hcoef : X^D ∣ a+b*p := hx.pow_left.dvd_of_dvd_mul_right hprod
  have hdiff : X^j ∣ (p-p').comp (C q * X) :=
    dvd_scaled_argument q (trunc_diff_dvd w hjk)
  have hcorr : X^k ∣ (a+b*p)*(p-p').comp (C q*X) := by
    have h := mul_dvd_mul hcoef hdiff
    rw [← pow_add] at h
    exact (pow_dvd_pow _ hcount).trans h
  convert dvd_add hr hcorr using 1
  simp only [r, twoJetResidual, sub_comp]
  ring

/-- Coordinate expansion used for the reverse transfer. The second
entry is the coefficient of the succeeding approximant direction. -/
theorem reverse_direction_split (a b c d p p' : K) :
    ((-p)*d-c, (-p)*(-b)+a) =
      ((a+b*p)*(-p')-(c+d*p-(a+b*p)*p'), a+b*p) := by
  apply Prod.ext <;> ring

/-- The forward direction is the same residual identity with the
off-diagonal signs reversed. -/
theorem forward_direction_split (a b c d p p' : K) :
    (a-p*c, b-p*d) =
      (a-c*p, (a-c*p)*(-p')-((-b)+d*p-(a-c*p)*p')) := by
  apply Prod.ext <;> ring

end Thin
