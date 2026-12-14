module

public import Perturb

@[expose] public section

namespace Multiplicity
open PowerSeries
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {f g : PowerSeries K}
  {i j : ℕ} {r : ℝ}

omit [IsUltrametricDist K] in
theorem Last.product_strict (hf : Last f r i) (hg : Last g r j) (hr : 0 < r)
    {a b : ℕ} (h : i < a ∨ j < b) :
    weight f r a * weight g r b < weight f r i * weight g r j := by
  rcases h with h|h
  · exact (mul_le_mul_of_nonneg_left (hg.le b) (weight_nn hr f a)).trans_lt
      (mul_lt_mul_of_pos_right (hf.strict a h) hg.pos)
  exact (mul_le_mul_of_nonneg_right (hf.le a) (weight_nn hr g b)).trans_lt
    (mul_lt_mul_of_pos_left (hg.strict b h) hf.pos)

theorem Last.product_weight (hf : Last f r i) (hg : Last g r j) (hr : 0 < r) :
    weight (f*g) r (i+j) = weight f r i * weight g r j := by
  have hu : IsNonarchimedean (norm : K → ℝ) := IsUltrametricDist.norm_add_le_max
  let z := fun x : ℕ × ℕ => coeff x.1 f * coeff x.2 g
  have h (a b : ℕ) (he : a+b = i+j) :
      ‖z (a,b)‖ * r^(i+j) = weight f r a * weight g r b := by
    simp only [z,norm_mul,weight,← he,pow_add]; rw [mul_mul_mul_comm]
  have hd : ∀ x ∈ Finset.antidiagonal (i+j), x ≠ (i,j) → ‖z x‖ < ‖z (i,j)‖ := by
    rintro ⟨a,b⟩ hx hn
    have he : a+b = i+j := Finset.mem_antidiagonal.mp hx
    apply lt_of_mul_lt_mul_right _ (pow_nonneg hr.le (i+j))
    rw [h a b he,h i j rfl]
    apply hf.product_strict hg hr
    simp only [ne_eq,Prod.mk.injEq] at hn
    omega
  have ha := hu.apply_sum_eq_of_lt (g := z) (k := (i,j)) norm_neg (Finset.mem_antidiagonal.mpr rfl) hd
  rw [weight,coeff_mul]
  exact (congrArg (fun x => x * r^(i+j)) ha).trans (h i j rfl)

theorem Last.mul (hf : Last f r i) (hg : Last g r j) (hr : 0 < r) :
    Last (f*g) r (i+j) := by
  have he := hf.product_weight hg hr
  refine ⟨by rw [he]; exact mul_pos hf.pos hg.pos,fun k => ?_,fun k hk => ?_⟩
  · rw [he]
    exact Bound.mul hf.le hg.le hr k
  obtain ⟨a,b,hab,h⟩ := weight_mul_witness hr f g k
  rw [he]
  exact h.trans_lt (hf.product_strict hg hr (by omega))

#print axioms Last.mul
end Multiplicity
