module

public import Pair
public import Bounds

@[expose] public section

namespace Multiplicity
open PowerSeries Filter

variable {K : Type*} [NormedField K] {g h : PowerSeries K} {r A : ℝ}

noncomputable def em (g h : PowerSeries K) := g * euler h - h * euler g

theorem em_eq (g h : PowerSeries K) : em g h = X * wr ![g,h] := by
  simp [em, euler, wr, Matrix.det_fin_two]
  ring

theorem em_poly (g h : Polynomial K) :
    em (g : PowerSeries K) (h : PowerSeries K) =
      ((Polynomial.X * pairW g h : Polynomial K) : PowerSeries K) := by
  simp [em, euler, pairW, derivative_coe]
  ring

theorem em_sub_left (g g' h : PowerSeries K) :
    em (g'-g) h = em g' h - em g h := by
  simp only [em, euler, map_sub]
  ring

theorem em_sub_right (g h h' : PowerSeries K) :
    em g (h'-h) = em g h' - em g h := by
  simp only [em, euler, map_sub]
  ring

variable [IsUltrametricDist K]

theorem Bound.em_bound {B : ℝ} (hg : Bound g r A) (hh : Bound h r B) (hr : 0 < r) :
    Bound (em g h) r (A*B) := by
  apply (hg.mul (hh.euler_bound hr) hr).sub _ hr
  rw [mul_comm A B]
  exact hh.mul (hg.euler_bound hr) hr

theorem em_trunc (hr : 0 < r) (hg : ConvergesOn g r) (hh : ConvergesOn h r)
    (ha : 0 < A) (hm : Bound (em g h) r A) :
    ∀ᶠ n : ℕ in atTop, gn r (Polynomial.X * pairW (trunc n g) (trunc n h)) ≤ A := by
  obtain ⟨B, hb, hB⟩ := hg.bounded hr
  obtain ⟨C, hc, hC⟩ := hh.bounded hr
  filter_upwards [hg.trunc_error (div_pos ha hc), hh.trunc_error (div_pos ha hb)] with n hn hn'
  have h1 := hn.em_bound (hC.truncated n) hr
  rw [div_mul_cancel₀ _ hc.ne', em_sub_left] at h1
  have h2 := hB.em_bound hn' hr
  rw [mul_div_cancel₀ _ hb.ne', em_sub_right] at h2
  have h3 := h1.add (h2.add hm hr) hr
  rw [sub_add_cancel, sub_add_cancel, em_poly] at h3
  obtain ⟨i, hi⟩ := (Polynomial.X * pairW (trunc n g) (trunc n h)).exists_eq_gaussNorm
    (NormedField.toAbsoluteValue K) r
  specialize h3 i
  rw [weight, Polynomial.coeff_coe] at h3
  rw [gn, hi]
  exact h3

/-- Equation (9) for convergent power series at any positive real radius. -/
theorem analytic_minor {p : ℕ} [Fact p.Prime] {g h : PowerSeries (PadicComplex p)}
    (hr : 0 < r) (hg : ConvergesOn g r) (hh : ConvergesOn h r)
    (hm : Bound (em g h) r A) (i j : ℕ) :
    ‖coeff i g * coeff j h - coeff j g * coeff i h‖ * r^(i+j) ≤
      ((i:ℝ)+j) * A := by
  have H (B : ℝ) (hb : A < B) :
      ‖coeff i g * coeff j h - coeff j g * coeff i h‖ * r^(i+j) ≤ ((i:ℝ)+j) * B := by
    obtain ⟨n, hn, hi, hj⟩ := ((em_trunc hr hg hh (hm.nn.trans_lt hb) (hm.mono hb.le)).and
      ((eventually_gt_atTop i).and (eventually_gt_atTop j))).exists
    have hpair := pair_minor hr (trunc n g) (trunc n h) i j
    simp only [coeff_trunc, ite_eq_left hi, ite_eq_left hj] at hpair
    exact hpair.trans (mul_le_mul_of_nonneg_left hn (by positivity))
  have hlim : Tendsto (fun x : ℝ => ((i:ℝ)+j) * x) (nhdsWithin A (Set.Ioi A))
      (nhds (((i:ℝ)+j) * A)) := (continuous_const.mul continuous_id).continuousWithinAt
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono H)

#print axioms analytic_minor
end Multiplicity
