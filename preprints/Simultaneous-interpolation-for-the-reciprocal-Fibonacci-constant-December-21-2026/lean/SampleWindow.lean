module

public import SampleGeometry

@[expose] public section

noncomputable section
namespace FibonacciSample
open Filter Finset Topology FibonacciMass FibonacciPrimary
open FibonacciSpacing.Numeric

theorem orientation_sq (r : Row) : (r.mode.sign:ℝ)^2 = 1 := by
  cases hs : r.mode.positive <;> norm_num [Mode.sign,hs]

theorem slope_le_eight (r : Row) : (r.mode.slope:ℝ) ≤ 8 := by
  cases r.mode <;> norm_num [Mode.slope]

theorem lo_pos {r : Row} (hr : r.Valid) : 0 < r.lo := by
  have hc := r.center_pos hr
  have hf : 0 < f := by norm_num [f,l]
  have hyf : r.y < f := hr.2.2.1.trans_lt (hr.2.2.2.1.trans_lt hr.2.2.2.2.1)
  have hsgn : r.mode.sign = 1 ∨ r.mode.sign = -1 := by
    cases hs : r.mode.positive <;> norm_num [Mode.sign,hs]
  unfold Row.lo
  rcases hsgn with h | h
  all_goals
    rw [h]
    exact lt_min (div_pos hf hc) (div_pos (by linarith [hr.2.1]) hc)

def clearance (r : Row) : ℝ := (r.gap:ℝ)*(r.lo:ℝ)-(r.y:ℝ)

theorem clearance_pos {r : Row} (hr : r.Valid) : 0 < clearance r := by
  have hc := r.center_pos hr
  have h : r.y < r.gap*r.lo := by
    unfold Row.lo
    rw [min_div_div_right hc.le, ← mul_div_assoc]
    exact hr.2.2.2.2.2.2
  unfold clearance
  exact sub_pos.mpr (by exact_mod_cast h)

theorem scale_ge_one {q : ℝ} (hq0 : 0 ≤ q) :
    1 ≤ sample q/(f:ℝ) := by
  have hf : (0:ℝ) < (f:ℝ) := by norm_num [f,l]
  have hg : (f:ℝ) ≤ (g:ℝ) := by norm_num [f,l,g,r]
  apply (le_div_iff₀ hf).mpr
  unfold sample
  nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hg)]

theorem loAt_ge {r : Row} (hr : r.Valid) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (r.lo:ℝ) ≤ r.loAt q := by
  have h := mul_le_mul_of_nonneg_right (scale_ge_one hq0)
    (by exact_mod_cast (lo_pos hr).le : 0 ≤ (r.lo:ℝ))
  have ht : (r.lo:ℝ) ≤ sample q/(f:ℝ)*(r.lo:ℝ) := by simpa only [one_mul] using h
  exact ht.trans (r.interval_subset hr hq0 hq1).1

theorem clearance_at {r : Row} (hr : r.Valid) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    r.widthAt q + clearance r ≤ (r.gap:ℝ)*r.loAt q := by
  let t := sample q/(f:ℝ)
  have hwidth := (r.widthAt_bounds hr hq0 hq1).2.2
  have hg : 0 ≤ (r.gap:ℝ) := by exact_mod_cast r.toLabel.gap_pos.le
  have hlo := mul_le_mul_of_nonneg_left (r.interval_subset hr hq0 hq1).1 hg
  have hclear := mul_le_mul_of_nonneg_right (scale_ge_one hq0) (clearance_pos hr).le
  change r.widthAt q ≤ t*(r.y:ℝ) at hwidth
  change (r.gap:ℝ)*(t*(r.lo:ℝ)) ≤ _ at hlo
  change 1*clearance r ≤ t*clearance r at hclear
  have ht : t*(r.y:ℝ)+t*clearance r = (r.gap:ℝ)*(t*(r.lo:ℝ)) := by
    unfold clearance
    ring
  linarith

theorem grid_distance {r : Row} {k : ℕ} {j : ℤ} (hk : 0 < k) (hk8 : k ≤ 8)
    (hj : (j:ℝ)/(k:ℝ) ≠ (r.center:ℝ)) :
    1/64 ≤ |(j:ℝ)/(k:ℝ)-(r.center:ℝ)| := by
  have hkp : (0:ℝ) < k := by exact_mod_cast hk
  have hkn : (k:ℝ) ≤ 8 := by exact_mod_cast hk8
  rw [cast_center] at hj ⊢
  have hden := mul_pos hkp (slope_pos r)
  have he : (j:ℝ)/(k:ℝ)-(r.layer:ℝ)/(r.mode.slope:ℝ) =
      ((j*(r.mode.slope:ℤ)-(r.layer:ℤ)*(k:ℤ):ℤ):ℝ)/((k:ℝ)*(r.mode.slope:ℝ)) := by
    push_cast
    field_simp [hkp.ne',(slope_pos r).ne']
  rw [← sub_ne_zero, he] at hj
  rw [he]
  have hnum : (j*(r.mode.slope:ℤ)-(r.layer:ℤ)*(k:ℤ):ℤ) ≠ 0 := by
    intro hz
    apply hj
    rw [hz,Int.cast_zero,zero_div]
  have hb : (1:ℝ) ≤ |((j*(r.mode.slope:ℤ)-(r.layer:ℤ)*(k:ℤ):ℤ):ℝ)| := by
    have hnz := abs_ne_zero.mpr hnum
    have hnon := abs_nonneg (j*(r.mode.slope:ℤ)-(r.layer:ℤ)*(k:ℤ))
    exact_mod_cast (show (1:ℤ) ≤ |j*(r.mode.slope:ℤ)-(r.layer:ℤ)*(k:ℤ)| by omega)
  rw [abs_div,abs_of_pos hden,le_div_iff₀ hden]
  nlinarith [mul_le_mul hkn (slope_le_eight r) (slope_pos r).le (show (0:ℝ) ≤ 8 by norm_num)]

theorem grid_gap_forward {r : Row} {k : ℕ} {j : ℤ} (hk : r.mode.guardedGrid k)
    (hj : 0 < (r.mode.sign:ℝ)*((j:ℝ)/(k:ℝ)-(r.center:ℝ))) :
    (r.gap:ℝ) ≤ (r.mode.sign:ℝ)*((j:ℝ)/(k:ℝ)-(r.center:ℝ)) := by
  have hq : (0:ℚ) < r.mode.sign*((j:ℚ)/(k:ℚ)-r.center) := by exact_mod_cast hj
  exact_mod_cast r.toLabel.gap_le_directed hk hq

/-- Enlarging the crossed window by any fixed distance introduces no other grid
point, uniformly as the normalized sample ranges over the full sample interval. -/
theorem no_other_grid {r : Row} (hr : r.Valid) {B : ℝ} (hB : 0 ≤ B) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℝ, 0 ≤ q → q ≤ 1 → ∀ d ∈ rowRanks r n q,
      ∀ (k : ℕ) (j : ℤ), r.mode.guardedGrid k →
        -B ≤ (r.mode.sign:ℝ)*((j:ℝ)/(k:ℝ)*(d:ℝ)-crossing r d) →
        (r.mode.sign:ℝ)*((j:ℝ)/(k:ℝ)*(d:ℝ)-crossing r d) ≤ r.widthAt q*(n:ℝ)+B →
        (j:ℝ)/(k:ℝ) = (r.center:ℝ) := by
  have hc := clearance_pos hr
  have hlo : 0 < (r.lo:ℝ) := by exact_mod_cast lo_pos hr
  obtain ⟨N,hN⟩ := exists_nat_gt (max (B/clearance r) (64*B/(r.lo:ℝ)))
  have h1 : B/clearance r < (N:ℝ) := (le_max_left _ _).trans_lt hN
  have h2 : 64*B/(r.lo:ℝ) < (N:ℝ) := (le_max_right _ _).trans_lt hN
  filter_upwards [eventually_ge_atTop N] with n hn q hq0 hq1 d hd k j hk jlo jhi
  have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hnc : B < (n:ℝ)*clearance r := lt_of_lt_of_le ((div_lt_iff₀ hc).mp h1)
    (mul_le_mul_of_nonneg_right hn' hc.le)
  have hnlo : 64*B < (n:ℝ)*(r.lo:ℝ) := lt_of_lt_of_le ((div_lt_iff₀ hlo).mp h2)
    (mul_le_mul_of_nonneg_right hn' hlo.le)
  have hdlo := (mem_innerRanks (rowEndpoints hr hq0 hq1).1 hd).1
  have hdl : 64*B < (d:ℝ) := hnlo.trans
    ((mul_le_mul_of_nonneg_left (loAt_ge hr hq0 hq1) (Nat.cast_nonneg n)).trans_lt hdlo)
  have hd' : 0 < (d:ℝ) := lt_of_le_of_lt (by positivity) hdl
  have hclear := mul_le_mul_of_nonneg_right (clearance_at hr hq0 hq1) (Nat.cast_nonneg (α:=ℝ) n)
  have hg : 0 < (r.gap:ℝ) := by exact_mod_cast r.toLabel.gap_pos
  have hgd := mul_lt_mul_of_pos_left hdlo hg
  let x := (j:ℝ)/(k:ℝ)-(r.center:ℝ)
  have hmul : (r.mode.sign:ℝ)*((j:ℝ)/(k:ℝ)*(d:ℝ)-crossing r d) =
      (r.mode.sign:ℝ)*x*(d:ℝ) := by unfold x crossing; ring
  rw [hmul] at jlo jhi
  by_contra hj
  by_cases hs : 0 < (r.mode.sign:ℝ)*x
  · have hh := mul_le_mul_of_nonneg_right (grid_gap_forward (r:=r) (j:=j) hk hs) hd'.le
    nlinarith
  · have hkp : 0 < k := by rcases Mode.guardedGrid_triple hk with rfl|rfl|rfl <;> decide
    have hk8 : k ≤ 8 := by rcases Mode.guardedGrid_triple hk with rfl|rfl|rfl <;> decide
    have hx : 1/64 ≤ |x| := grid_distance hkp hk8 hj
    have hsgn : (r.mode.sign:ℝ)=1 ∨ (r.mode.sign:ℝ)=-1 := by
      cases hm : r.mode.positive <;> norm_num [Mode.sign,hm]
    have he : (r.mode.sign:ℝ)*x = -|x| := by
      rcases hsgn with hh | hh
      · rw [hh,one_mul] at hs ⊢
        rw [abs_of_nonpos (not_lt.mp hs), neg_neg]
      · rw [hh,neg_one_mul] at hs ⊢
        rw [abs_of_nonneg (by linarith : 0 ≤ x)]
    rw [he] at jlo
    have hb := mul_le_mul_of_nonneg_right hx hd'.le
    nlinarith

end FibonacciSample
