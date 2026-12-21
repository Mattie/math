module

public import MassBounds

@[expose] public section

noncomputable section
namespace FibonacciMass
open FibonacciSpacing.Numeric

theorem Row.center_pos {r : Row} (h : r.Valid) : 0 < r.center := by
  unfold Label.center
  have hl : 0 < r.layer := h.1.1
  have hk : 0 < r.mode.slope := by cases r.mode <;> decide
  exact div_pos (by exact_mod_cast hl) (by exact_mod_cast hk)

theorem Label.gapAt_pos (l : Label) {k : ℕ} (hk : 0 < k) : 0 < l.gapAt k := by
  unfold Label.gapAt
  have hx := Int.lt_floor_add_one ((k : ℚ) * l.mode.sign * l.center)
  change (k : ℚ)*l.mode.sign*l.center < (((k : ℚ)*l.mode.sign*l.center).floor : ℚ)+1 at hx
  exact div_pos (sub_pos.mpr hx) (by exact_mod_cast hk)

theorem Label.gap_pos (l : Label) : 0 < l.gap := by
  unfold Label.gap
  split
  · exact lt_min (l.gapAt_pos (by decide)) (l.gapAt_pos (by decide))
  · exact lt_min (l.gapAt_pos (by decide))
      (lt_min (l.gapAt_pos (by decide)) (l.gapAt_pos (by decide)))

theorem Mode.guardedGrid_triple {m : Mode} {k : ℕ} (h : m.guardedGrid k) :
    k = 6 ∨ k = 7 ∨ k = 8 := by
  rcases h with h | ⟨h,_⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem Label.gapAt_le {l : Label} {k : ℕ} {j : ℤ} (hk : 0 < k)
    (hj : (k : ℚ)*l.mode.sign*l.center < j) :
    l.gapAt k ≤ j/(k : ℚ) - l.mode.sign*l.center := by
  let x : ℚ := k*l.mode.sign*l.center
  have h : ⌊x⌋ + 1 ≤ j := Int.add_one_le_iff.mpr (Int.floor_lt.mpr hj)
  have hc : (x.floor : ℚ) + 1 ≤ j := by exact_mod_cast h
  have hk' : 0 < (k : ℚ) := by exact_mod_cast hk
  unfold Label.gapAt
  apply (div_le_iff₀ hk').mpr
  have eq : ((j : ℚ)/(k : ℚ) - l.mode.sign*l.center)*(k : ℚ) = j-x := by
    field_simp
    unfold x
    ring
  rw [eq]
  exact sub_le_sub_right hc x

theorem Label.gap_le_directed {l : Label} {k : ℕ} {j : ℤ}
    (hk : l.mode.guardedGrid k)
    (hj : 0 < l.mode.sign * (j/(k : ℚ)-l.center)) :
    l.gap ≤ l.mode.sign * (j/(k : ℚ)-l.center) := by
  have hk' : 0 < k := by rcases Mode.guardedGrid_triple hk with rfl | rfl | rfl <;> decide
  have hq : (0:ℚ) < k := by exact_mod_cast hk'
  have hg : l.gap ≤ l.gapAt k := by
    unfold Label.gap
    rcases hk with rfl | ⟨rfl,h⟩ | rfl
    · split <;> exact min_le_left _ _
    · rw [ite_eq_right h]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · split
      · exact min_le_right _ _
      · exact (min_le_right _ _).trans (min_le_right _ _)
  apply hg.trans
  cases hm : l.mode.positive
  · have hs : l.mode.sign = -1 := by simp [Mode.sign, hm]
    have hlt : (k:ℚ)*l.mode.sign*l.center < (-j : ℤ) := by
      rw [hs, Int.cast_neg]
      rw [hs] at hj
      have h := (div_lt_iff₀ hq).mp (show (j:ℚ)/(k:ℚ) < l.center by linarith)
      linarith
    have bound := l.gapAt_le hk' hlt
    rw [hs, Int.cast_neg] at bound
    rw [hs]
    rw [neg_div] at bound
    linarith
  · have hs : l.mode.sign = 1 := by simp [Mode.sign, hm]
    have hlt : (k:ℚ)*l.mode.sign*l.center < j := by
      rw [hs] at hj ⊢
      have h := (lt_div_iff₀ hq).mp (show l.center < (j:ℚ)/(k:ℚ) by linarith)
      simpa only [mul_one, mul_comm] using h
    simpa only [hs, one_mul] using l.gapAt_le hk' hlt

def sample (q : ℝ) : ℝ := (1-q)*(f:ℝ)+q*(g:ℝ)
def Row.widthAt (r : Row) (q : ℝ) : ℝ := (1-q)*(r.y:ℝ)+q*(r.Y:ℝ)
def Row.loAt (r : Row) (q : ℝ) : ℝ :=
  min (sample q/(r.center:ℝ)) ((sample q-(r.mode.sign:ℝ)*r.widthAt q)/(r.center:ℝ))
def Row.hiAt (r : Row) (q : ℝ) : ℝ :=
  max (sample q/(r.center:ℝ)) ((sample q-(r.mode.sign:ℝ)*r.widthAt q)/(r.center:ℝ))

theorem sample_pos {q : ℝ} (h0 : 0 ≤ q) (_h1 : q ≤ 1) : 0 < sample q := by
  have hf : (0:ℝ) < (f:ℝ) := by norm_num [f,l]
  have hfg : (f:ℝ) ≤ (g:ℝ) := by norm_num [f,l,g,FibonacciSpacing.Numeric.r]
  show 0 < (1-q)*(f:ℝ)+q*(g:ℝ)
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr hfg)]

theorem Row.widthAt_bounds {r : Row} (hr : r.Valid) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    0 < r.widthAt q ∧ r.widthAt q ≤ (r.mode.cutoff:ℝ) ∧
    r.widthAt q ≤ (sample q/(f:ℝ))*(r.y:ℝ) := by
  have hY : (r.Y:ℝ) ≤ (r.mode.cutoff:ℝ) := by exact_mod_cast hr.2.2.2.1
  have hyY : (r.y:ℝ) ≤ (r.Y:ℝ) := by exact_mod_cast hr.2.2.1
  have hy : (0:ℝ) < (r.y:ℝ) := by exact_mod_cast hr.2.1
  have hf : (0:ℝ) < (f:ℝ) := by norm_num [f,l]
  have hratio : (f:ℝ)*(r.Y:ℝ) ≤ (g:ℝ)*(r.y:ℝ) := by exact_mod_cast hr.2.2.2.2.2.1
  have hw := FibonacciSpacing.width h0 h1 (hyY.trans hY) hY hratio
  refine ⟨?_, hw.1, ?_⟩
  · unfold Row.widthAt
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr hyY)]
  · rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hf).mpr (by simpa only [mul_comm, Row.widthAt, sample] using hw.2)

theorem Row.interval_subset {r : Row} (hr : r.Valid) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    sample q/(f:ℝ)*(r.lo:ℝ) ≤ r.loAt q ∧
    r.hiAt q ≤ sample q/(f:ℝ)*(r.hi:ℝ) := by
  let ratio := sample q/(f:ℝ)
  have hc : (0:ℝ) < (r.center:ℝ) := by exact_mod_cast r.center_pos hr
  have hf : (0:ℝ) < (f:ℝ) := by norm_num [f,l]
  have hratio : 0 ≤ ratio := (div_pos (sample_pos h0 h1) hf).le
  have hw := r.widthAt_bounds hr h0 h1
  have hsample : ratio*(f:ℝ) = sample q := div_mul_cancel₀ _ hf.ne'
  have hcenter : ratio*((f:ℝ)/(r.center:ℝ)) = sample q/(r.center:ℝ) := by
    rw [← mul_div_assoc, hsample]
  have he : ratio*(((f:ℝ)-(r.mode.sign:ℝ)*(r.y:ℝ))/(r.center:ℝ)) =
      (sample q-(r.mode.sign:ℝ)*(ratio*(r.y:ℝ)))/(r.center:ℝ) := by
    rw [← mul_div_assoc, mul_sub, hsample]
    ring
  change ratio*(r.lo:ℝ) ≤ r.loAt q ∧ r.hiAt q ≤ ratio*(r.hi:ℝ)
  unfold Row.lo Row.hi Row.loAt Row.hiAt
  rw [Rat.cast_min, Rat.cast_max, mul_min_of_nonneg _ _ hratio, mul_max_of_nonneg _ _ hratio]
  push_cast
  rw [hcenter, he]
  cases hm : r.mode.positive
  · have hs : r.mode.sign = -1 := by simp [Mode.sign, hm]
    have h1' : sample q/(r.center:ℝ) ≤ (sample q-(-1:ℝ)*r.widthAt q)/(r.center:ℝ) :=
      (div_le_div_iff_of_pos_right hc).mpr (by linarith [hw.1])
    have h2' : (sample q-(-1:ℝ)*r.widthAt q)/(r.center:ℝ) ≤
        (sample q-(-1:ℝ)*(ratio*(r.y:ℝ)))/(r.center:ℝ) :=
      (div_le_div_iff_of_pos_right hc).mpr (by linarith [hw.2.2])
    simp only [hs, Rat.cast_neg, Rat.cast_one, min_eq_left h1', min_eq_left (h1'.trans h2'),
      max_eq_right h1', max_eq_right (h1'.trans h2')]
    exact ⟨le_rfl, h2'⟩
  · have hs : r.mode.sign = 1 := by simp [Mode.sign, hm]
    have h1' : (sample q-(1:ℝ)*r.widthAt q)/(r.center:ℝ) ≤ sample q/(r.center:ℝ) :=
      (div_le_div_iff_of_pos_right hc).mpr (by linarith [hw.1])
    have h2' : (sample q-(1:ℝ)*(ratio*(r.y:ℝ)))/(r.center:ℝ) ≤
        (sample q-(1:ℝ)*r.widthAt q)/(r.center:ℝ) :=
      (div_le_div_iff_of_pos_right hc).mpr (by linarith [hw.2.2])
    simp only [hs, Rat.cast_one, min_eq_right h1', min_eq_right (h2'.trans h1'),
      max_eq_left h1', max_eq_left (h2'.trans h1')]
    exact ⟨h2', le_rfl⟩

end FibonacciMass
