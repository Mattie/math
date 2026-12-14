module

public import Bounds
public import LastPoly

@[expose] public section

namespace Multiplicity
open PowerSeries

variable {K : Type*} [NormedField K] {r A B : ℝ} {f g : PowerSeries K} {i : ℕ}

noncomputable def term (i : ℕ) (a : K) : PowerSeries K := X^i * C a

theorem weight_term (i : ℕ) (a : K) (r : ℝ) :
    weight (term i a) r i = ‖a‖ * r^i := by simp [weight, term, coeff_mul_C]

theorem weight_other (a : K) (r : ℝ) {i j : ℕ} (h : j ≠ i) :
    weight (term i a) r j = 0 := by simp [weight, term, coeff_mul_C, coeff_X_pow, h]

theorem term_bound (hr : 0 < r) (a : K) (i : ℕ) :
    Bound (term i a) r (‖a‖*r^i) := by
  intro j
  by_cases h : j = i
  · subst j; exact (weight_term i a r).le
  rw [weight_other _ _ h]
  positivity

theorem conv_term (hr : 0 < r) (a : K) (i : ℕ) : ConvergesOn (term i a) r := by
  have h := converges_poly hr ((Polynomial.X : Polynomial K)^i * Polynomial.C a)
  rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_C] at h
  exact h

theorem term_mul (i j : ℕ) (a b : K) : term i a * term j b = term (i+j) (a*b) := by
  rw [term, term, term, map_mul, pow_add, mul_mul_mul_comm]

theorem euler_term (i : ℕ) (a : K) : euler (term i a) = term i (a*i) := by
  ext j
  rw [coeff_euler]
  unfold term
  rw [coeff_mul_C, coeff_mul_C]
  by_cases h : j = i
  · subst j; simp
  simp [coeff_X_pow, h]

variable [IsUltrametricDist K]

theorem weight_add (hr : 0 < r) (f g : PowerSeries K) (i : ℕ) :
    weight (f+g) r i ≤ max (weight f r i) (weight g r i) := by
  rw [weight, map_add]
  apply (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _)
    (pow_nonneg hr.le _)).trans
  rw [max_mul_of_nonneg _ _ (pow_nonneg hr.le _)]
  exact le_rfl

theorem weight_dominant (hr : 0 < r) (h : weight g r i < weight f r i) :
    weight (f+g) r i = weight f r i := by
  have hh := weight_add hr (f+g) (-g) i
  rw [add_neg_cancel_right, show weight (-g) r i = weight g r i by simp [weight]] at hh
  exact le_antisymm ((weight_add hr f g i).trans (max_le le_rfl h.le))
    ((le_max_iff.mp hh).resolve_right h.not_ge)

theorem Last.perturb (hr : 0 < r) (hf : Last f r i) (hg : Bound g r B)
    (h : B < weight f r i) : Last (f+g) r i := by
  have he := weight_dominant hr ((hg i).trans_lt h)
  refine ⟨by rw [he]; exact hf.pos, fun j => ?_, fun j hj => ?_⟩
  · rw [he]
    exact (weight_add hr f g j).trans (max_le (hf.le j) ((hg j).trans h.le))
  · rw [he]
    exact (weight_add hr f g j).trans_lt (max_lt (hf.strict j hj) ((hg j).trans_lt h))

theorem term_peak (hr : 0 < r) {a : K} (hg : Bound g r B)
    (h : B < ‖a‖ * r^i) : Last (term i a + g) r i := by
  have ha : a ≠ 0 := by
    intro he
    simp [he] at h
    exact h.not_ge hg.nn
  exact Last.perturb hr (last_pow_C hr ha i) hg ((weight_term i a r).symm ▸ h)

end Multiplicity
