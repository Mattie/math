module

public import Disk
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Multiplicity
open Filter PowerSeries
variable {K : Type*} [NormedField K]
variable {f g : PowerSeries K} {r a b : ℝ}

def Bound (f : PowerSeries K) (r a : ℝ) := ∀ i, weight f r i ≤ a

theorem weight_nn (hr : 0 < r) (f : PowerSeries K) (i : ℕ) : 0 ≤ weight f r i :=
  mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)

theorem Bound.nn (hf : Bound f r a) : 0 ≤ a := by
  have h := hf 0
  simp [weight] at h
  exact (norm_nonneg _).trans h

theorem Bound.mono (hf : Bound f r a) (hab : a ≤ b) : Bound f r b :=
  fun i => (hf i).trans hab

theorem ConvergesOn.bounded (hf : ConvergesOn f r) (hr : 0 < r) :
    ∃ a, 0 < a ∧ Bound f r a := by
  by_cases h : f = 0
  · exact ⟨1, zero_lt_one, fun i => by simp [weight, h]⟩
  obtain ⟨i, hi⟩ := hf.exists_last h hr
  exact ⟨_, hi.pos, hi.le⟩

variable [IsUltrametricDist K]

theorem Bound.add (hf : Bound f r a) (hg : Bound g r a) (hr : 0 < r) :
    Bound (f+g) r a := by
  intro i
  rw [weight, map_add]
  apply (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _)
    (pow_nonneg hr.le _)).trans
  rw [max_mul_of_nonneg _ _ (pow_nonneg hr.le _)]
  exact max_le (hf i) (hg i)

theorem Bound.sub (hf : Bound f r a) (hg : Bound g r a) (hr : 0 < r) :
    Bound (f-g) r a := by
  rw [sub_eq_add_neg]
  apply hf.add _ hr
  intro i
  simpa [weight] using hg i

theorem weight_mul_witness (hr : 0 < r) (f g : PowerSeries K) (k : ℕ) :
    ∃ i j, i+j = k ∧ weight (f*g) r k ≤ weight f r i * weight g r j := by
  have ha : (Finset.antidiagonal k).Nonempty := ⟨(0,k), Finset.mem_antidiagonal.mpr (zero_add k)⟩
  have hu : IsNonarchimedean (norm : K → ℝ) := IsUltrametricDist.norm_add_le_max
  obtain ⟨⟨i,j⟩, hij, h⟩ := hu.finset_image_add_of_nonempty
    (g := fun x : ℕ × ℕ => coeff x.1 f * coeff x.2 g) ha
  have he : i+j = k := Finset.mem_antidiagonal.mp hij
  refine ⟨i,j,he,?_⟩
  rw [weight, coeff_mul]
  refine (mul_le_mul_of_nonneg_right h (pow_nonneg hr.le _)).trans ?_
  simp only [norm_mul, weight, ← he, pow_add]
  exact (mul_mul_mul_comm _ _ _ _).le

theorem Bound.mul (hf : Bound f r a) (hg : Bound g r b) (hr : 0 < r) :
    Bound (f*g) r (a*b) := by
  intro k
  obtain ⟨i,j,_,h⟩ := weight_mul_witness hr f g k
  exact h.trans (mul_le_mul (hf i) (hg j) (weight_nn hr _ _) hf.nn)

noncomputable def euler (f : PowerSeries K) := X * derivative f

omit [IsUltrametricDist K] in
theorem coeff_euler (f : PowerSeries K) (i : ℕ) :
    coeff i (euler f) = coeff i f * i := by
  cases i with
  | zero => simp [euler]
  | succ i => rw [euler, coeff_succ_X_mul, coeff_derivative, Nat.cast_succ]

theorem Bound.euler_bound (hf : Bound f r a) (hr : 0 < r) : Bound (euler f) r a := by
  intro i
  rw [weight, coeff_euler, norm_mul]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K i))
    (pow_nonneg hr.le _)).trans (hf i)

omit [IsUltrametricDist K] in
theorem Bound.truncated (hf : Bound f r a) (n : ℕ) : Bound (trunc n f : PowerSeries K) r a := by
  intro i
  rw [weight, Polynomial.coeff_coe, coeff_trunc]
  split
  · exact hf i
  · simpa using hf.nn

omit [IsUltrametricDist K] in
theorem ConvergesOn.trunc_error (hf : ConvergesOn f r) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, Bound ((trunc n f : PowerSeries K) - f) r a := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hf.eventually (gt_mem_nhds ha))
  filter_upwards [eventually_ge_atTop N] with n hn
  intro i
  rw [weight, map_sub, Polynomial.coeff_coe, coeff_trunc]
  split
  · simpa using ha.le
  · rename_i hi
    rw [zero_sub, norm_neg]
    exact (hN i (by omega)).le

end Multiplicity
