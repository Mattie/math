module

public import PrimarySegment
public import PrimaryParity
public import MassMean

@[expose] public section

noncomputable section
namespace FibonacciPrimary
open Finset Filter Topology FibonacciMass MeasureScout.Density
open FibonacciSpacing.Numeric

def accepted (r : Row) (d : ℕ) : Prop :=
  if r.mode = .twoPos then d % 4 = 2 else True
instance (r : Row) : DecidablePred (accepted r) := fun d => by unfold accepted; infer_instance

def rowRanks (r : Row) (n : ℕ) (q : ℝ) : Finset ℕ :=
  innerRanks (accepted r) n (r.loAt q) (r.hiAt q)

def rowDensity (r : Row) (q : ℝ) : ℝ :=
  (rho:ℝ)/((r.center:ℝ)^2*(r.mode.factor:ℝ)) *
    FibonacciSpacing.area (sample q) (r.widthAt q) (r.mode.sign:ℝ)

theorem accepted_asymp (r : Row) :
    asymp (primaryPrefix (accepted r)) (MeasureScout.Density.c/(r.mode.factor:ℝ)) := by
  by_cases h : r.mode = .twoPos
  · have hc : r.mode.factor = 6 := by simp [h, Mode.factor]
    have he : primaryPrefix (accepted r) = primaryPrefix (fun d => d % 4 = 2) := by
      funext n
      unfold primaryPrefix
      apply sum_congr _ (fun _ _ => rfl)
      ext d
      simp [accepted,h]
    simpa only [he,hc,Rat.cast_ofNat] using primary_two_mod_four_asymp
  · have hc : r.mode.factor = 1 := by cases hm : r.mode <;> simp_all [Mode.factor]
    have he : primaryPrefix (accepted r) = primaryPrefix (fun _ => True) := by
      funext n
      unfold primaryPrefix
      apply sum_congr _ (fun _ _ => rfl)
      ext d
      simp [accepted,h]
    simpa only [he,hc,Rat.cast_one,div_one] using primary_all_asymp

theorem rowEndpoints {r : Row} (hr : r.Valid) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ r.loAt q ∧ r.loAt q ≤ r.hiAt q ∧
      r.hiAt q ≤ ((g:ℝ)+(r.mode.cutoff:ℝ))/(r.center:ℝ) := by
  have hc : 0 < (r.center:ℝ) := by exact_mod_cast r.center_pos hr
  have hcut : (r.mode.cutoff:ℝ) < (f:ℝ) := by exact_mod_cast hr.2.2.2.2.1
  have hfg : (f:ℝ) ≤ (g:ℝ) := by norm_num [f,g,l,FibonacciSpacing.Numeric.r]
  have htf : (f:ℝ) ≤ sample q := by unfold sample; nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hfg)]
  have htg : sample q ≤ (g:ℝ) := by
    unfold sample
    nlinarith [mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr hfg)]
  have hw := r.widthAt_bounds hr hq0 hq1
  have hsgn : (r.mode.sign:ℝ) = 1 ∨ (r.mode.sign:ℝ) = -1 := by
    cases hm : r.mode.positive <;> simp [Mode.sign, hm]
  rcases hsgn with hs | hs
  all_goals
    unfold Row.loAt Row.hiAt
    rw [hs]
    refine ⟨le_min (div_nonneg (sample_pos hq0 hq1).le hc.le) (div_nonneg (by linarith) hc.le),
      (min_le_left _ _).trans (le_max_left _ _), max_le ?_ ?_⟩
    · apply (div_le_div_iff_of_pos_right hc).mpr
      linarith
    · apply (div_le_div_iff_of_pos_right hc).mpr
      linarith

theorem rowArea {r : Row} (hr : r.Valid) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    r.hiAt q ^ 2 - r.loAt q ^ 2 =
      FibonacciSpacing.area (sample q) (r.widthAt q) (r.mode.sign:ℝ)/(r.center:ℝ)^2 := by
  have hc : 0 < (r.center:ℝ) := by exact_mod_cast r.center_pos hr
  have hw := (r.widthAt_bounds hr hq0 hq1).1
  unfold Row.loAt Row.hiAt FibonacciSpacing.area
  cases hm : r.mode.positive
  · have hs : (r.mode.sign:ℝ) = -1 := by simp [Mode.sign, hm]
    rw [hs]
    have he : sample q / (r.center:ℝ) ≤ (sample q - (-1:ℝ)*r.widthAt q)/(r.center:ℝ) :=
      (div_le_div_iff_of_pos_right hc).mpr (by linarith)
    rw [max_eq_right he, min_eq_left he]
    field_simp
    ring
  · have hs : (r.mode.sign:ℝ) = 1 := by simp [Mode.sign, hm]
    rw [hs]
    have he : (sample q - (1:ℝ)*r.widthAt q)/(r.center:ℝ) ≤ sample q / (r.center:ℝ) :=
      (div_le_div_iff_of_pos_right hc).mpr (by linarith)
    rw [max_eq_left he, min_eq_right he]
    field_simp
    ring

theorem row_lower {r : Row} (hr : r.Valid) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      rowDensity r q-ε ≤ MeasureScout.lg (primaryProduct (rowRanks r n q))/(n:ℝ)^2 := by
  let C := ((g:ℝ)+(r.mode.cutoff:ℝ))/(r.center:ℝ)
  have hC : 0 ≤ C := by
    obtain ⟨hlo, horder, hhi⟩ := rowEndpoints hr (q:=0) (by norm_num) (by norm_num)
    exact hlo.trans (horder.trans hhi)
  filter_upwards [uniform_inner_lower (accepted_asymp r) hC hε] with n hn q hq0 hq1
  obtain ⟨hlo,horder,hhi⟩ := rowEndpoints hr hq0 hq1
  have hd := hn _ _ hlo horder hhi
  have hfac : 0 < (r.mode.factor:ℝ) := by cases r.mode <;> norm_num [Mode.factor]
  have harea := rowArea hr hq0 hq1
  have hnon : 0 ≤ r.hiAt q^2-r.loAt q^2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ hlo horder 2)
  have hρ : (rho:ℝ)/(r.mode.factor:ℝ) ≤ MeasureScout.Density.c/(r.mode.factor:ℝ) :=
    div_le_div_of_nonneg_right rho_le hfac.le
  have he :
      rowDensity r q = ((rho:ℝ)/(r.mode.factor:ℝ))*(r.hiAt q^2-r.loAt q^2) := by
    rw [rowDensity,harea]
    ring
  rw [he]
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_right hρ hnon) _).trans hd

end FibonacciPrimary
