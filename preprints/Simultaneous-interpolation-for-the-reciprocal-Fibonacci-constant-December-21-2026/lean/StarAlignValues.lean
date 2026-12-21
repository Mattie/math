module

public import StarAlignSeries

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped goldenRatio Topology

noncomputable section

namespace FibFrame.Packed

open Thin

def starX : ℂ := (φ⁻¹ : ℝ)
def starQ : ℂ := -starX^2

theorem starX_le : ‖starX‖ ≤ 2/3 := by
  have hφ : (3:ℝ)/2 ≤ φ := by
    by_contra! h
    have hm := mul_le_mul_of_nonneg_right h.le Real.goldenRatio_pos.le
    nlinarith [Real.goldenRatio_sq]
  rw [starX, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr Real.goldenRatio_pos.le)]
  rw [inv_le_comm₀ Real.goldenRatio_pos (by norm_num : (0:ℝ) < 2/3)]
  norm_num
  exact hφ

theorem starQ_le : ‖starQ‖ ≤ 1/2 := by
  rw [starQ, norm_neg, norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) starX_le 2).trans (by norm_num)

theorem starQ_ne : starQ ≠ 0 := by
  unfold starQ starX
  exact neg_ne_zero.mpr (pow_ne_zero _ (by exact_mod_cast inv_ne_zero Real.goldenRatio_pos.ne'))

theorem starQ_eq : starQ = (goldenEmbPlus jetTau⁻¹ : ℝ) := by
  unfold starQ starX
  rw [jetTau, map_inv₀, map_neg, map_pow, goldenEmbPlus_alpha, inv_neg]
  push_cast
  rw [inv_pow]

theorem starArg_eq (n : ℕ) : (plusArg n : ℂ) = starQ^n := by
  rw [plusArg_pow, Complex.ofReal_pow, starQ_eq]

private theorem starQ_pow_ne_one {n : ℕ} (hn : 0 < n) : 1 - starQ^n ≠ 0 := by
  intro h
  have hz : starQ^n = 1 := sub_eq_zero.mp h |>.symm
  have hlt := pow_lt_one₀ (norm_nonneg starQ) (starQ_le.trans_lt (by norm_num)) hn.ne'
  rw [← norm_pow,hz,norm_one] at hlt
  exact lt_irrefl _ hlt

private theorem starX12 : starX^12 = starQ^6 := by unfold starQ; ring
private theorem starX14 : starX^14 = -starQ^7 := by unfold starQ; ring
private theorem starX28 : starX^28 = starQ^14 := by unfold starQ; ring

theorem starAlign_at_x :
    (1-starQ^9)*starOtherSum starX starQ starX = (1+starQ^8)*starSum starX starQ starX := by
  have hy : ‖starX‖ ≤ 1 := starX_le.trans (by norm_num)
  have hxq : ‖starQ‖ < 1 := starQ_le.trans_lt (by norm_num)
  have ha : Summable (starTerm starX starQ starX) := by
    apply Summable.of_norm_bounded (g := fun r => 1024*(9/10:ℝ)^r)
    · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num : (9/10:ℝ) < 1)).mul_left 1024
    · exact star_term_geom starX_le starQ_le hy
  have hb : Summable (starOther starX starQ starX) := by
    apply Summable.of_norm_bounded (g := fun r => 3072*(9/10:ℝ)^r)
    · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num : (9/10:ℝ) < 1)).mul_left 3072
    · exact star_other_geom starX_le starQ_le hy
  refine starAlign_telescope hxq ha hb ?_ ?_
  · intro r
    rw [starOther, starX14, starX28]
    simp only [mul_neg, sub_neg_eq_add, ← pow_add]
    rw [show r+2+14 = 16+r by omega, show r+1+7 = 8+r by omega]
    field_simp [starQ_pow_ne_one (by omega : 0 < 16+r)]
  · intro r
    rw [starTerm, starStep, starX12, starX14, starX28]
    simp only [mul_neg, sub_neg_eq_add, ← pow_add]
    rw [show r+1+6 = 7+r by omega, show r+1+7 = 8+r by omega, show r+2+14 = 16+r by omega,
      ← pow_succ' starQ r]
    have hx : starX*starX = -starQ := by unfold starQ; ring
    rw [hx]
    field_simp [starQ_pow_ne_one (by omega : 0 < 16+r), starQ_pow_ne_one (by omega : 0 < r+1)]

end FibFrame.Packed
