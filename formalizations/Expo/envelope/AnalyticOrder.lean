module

public import Expansion
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-!
# Hasse coefficients and analytic order

In one variable, Mathlib's change-of-center expansion gives the binomial
formula for every translated coefficient. We identify the order certified
by these coefficients with `analyticOrderAt` of the exponential polynomial.
-/

open Filter Finset FormalMultilinearSeries
open scoped Topology NNReal ENNReal

namespace Expo.AnalyticOrder

variable {K : Type*} [NontriviallyNormedField K]

/-- In degree `h + k`, each choice of the `k` positions evaluated at `x` gives
the same contribution to the coefficient of degree `h` at the new center. -/
private theorem shift_term (p : FormalMultilinearSeries K K K) (x : K) (h k : ℕ) :
    (p.changeOriginSeries h k (fun _ => x)) (fun _ => 1) =
      ((k + h).choose h : K) * p.coeff (k + h) * x ^ (k + h - h) := by
  have he (s : {s : Finset (Fin (h + k)) // s.card = k}) :
      p.changeOriginSeriesTerm h k s.val s.property (fun _ => x) (fun _ => 1) =
        x ^ k * p.coeff (h + k) := by
    rw [changeOriginSeriesTerm_apply, apply_eq_prod_smul_coeff, smul_eq_mul,
      Finset.prod_piecewise, Finset.univ_inter, Finset.prod_const, s.property,
      Finset.prod_const_one, mul_one]
  simp only [changeOriginSeries, _root_.sum_apply, he]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin,
    nsmul_eq_mul, ← Nat.choose_symm_add, Nat.add_sub_cancel, Nat.add_comm k h]
  ring

variable {ρ : ℝ}

private theorem norm_lt_iff (hr : 0 < ρ) (x : K) :
    (‖x‖₊ : ℝ≥0∞) < ENNReal.ofReal ρ ↔ ‖x‖ < ρ := by
  rw [ENNReal.coe_nnreal_eq, coe_nnnorm, ENNReal.ofReal_lt_ofReal_iff hr]

variable [CompleteSpace K]

/-- The full series defining the translated coefficient converges to the
coefficient computed by `FormalMultilinearSeries.changeOrigin`. -/
theorem hasSum_changeOrigin (p : FormalMultilinearSeries K K K) (x : K)
    (hx : (‖x‖₊ : ℝ≥0∞) < p.radius) (h : ℕ) :
    HasSum (fun j : ℕ => (j.choose h : K) * p.coeff j * x ^ (j - h))
      ((p.changeOrigin x).coeff h) := by
  have hsum := (p.hasFPowerSeriesOnBall_changeOrigin h hx.pos).hasSum
    (mem_eball_zero_iff.mpr hx)
  rw [zero_add] at hsum
  have he := ContinuousMultilinearMap.hasSum_eval hsum (fun _ => (1 : K))
  rw [← hasSum_nat_add_iff' h]
  have hzero : ∑ j ∈ Finset.range h, (j.choose h : K) * p.coeff j * x ^ (j - h) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj)]
  rw [hzero, sub_zero]
  simp only [shift_term] at he
  exact he

variable [CharZero K] {a : ℕ → K} {f : K → K}

/-- The Hasse coefficient equals the normalized iterated derivative at an
interior center. -/
theorem hasse_eq (hf : HasFPowerSeriesOnBall f (ofScalars K a) 0 (ENNReal.ofReal ρ))
    (x : K) (hx : ‖x‖ < ρ) (h : ℕ) :
    Strassmann.hasse a x h = iteratedDeriv h f x / (h.factorial : K) := by
  have hmem := (norm_lt_iff ((norm_nonneg x).trans_lt hx) x).mpr hx
  have ht := hf.changeOrigin hmem
  rw [zero_add] at ht
  have heq := ht.hasFPowerSeriesAt.eq_formalMultilinearSeries ht.analyticAt.hasFPowerSeriesAt
  have hsum := hasSum_changeOrigin (ofScalars K a) x (hmem.trans_le hf.r_le) h
  rw [heq] at hsum
  simpa only [Strassmann.hasse, coeff_ofScalars] using hsum.tsum_eq

/-- Translate a finite certificate of vanishing into Mathlib's analytic order. -/
theorem le_order_iff (hf : HasFPowerSeriesOnBall f (ofScalars K a) 0 (ENNReal.ofReal ρ))
    (x : K) (hx : ‖x‖ < ρ) (l : ℕ) :
    (l : ℕ∞) ≤ analyticOrderAt f x ↔ ∀ h < l, Strassmann.hasse a x h = 0 := by
  have hmem := (norm_lt_iff ((norm_nonneg x).trans_lt hx) x).mpr hx
  have hfx := hf.analyticAt_of_mem (mem_eball_zero_iff.mpr hmem)
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hfx]
  simp only [hasse_eq hf x hx, div_eq_zero_iff, Nat.cast_eq_zero, Nat.factorial_ne_zero,
    or_false]

variable [IsUltrametricDist K] {p : ℕ}

/-- A uniform bound at the boundary of the disk suffices for the power
series on its interior. No restriction on the weights is needed. -/
theorem powerSeries (hp : p.Prime) (hr : 0 < ρ) (hr1 : ρ < 1)
    (hrad : ρ ^ (p - 1) = ‖(p : K)‖) (U : Finset ℕ) (d : ℕ → ℕ)
    (u : ℕ → K) (w : ℕ → ℕ → K) (hu : ∀ i ∈ U, ‖u i‖ ≤ 1) :
    HasFPowerSeriesOnBall
      (fun z : K => ∑ i ∈ U, (∑ h ∈ range (d i), w h i * z ^ h / (h.factorial : K)) *
        NormedSpace.exp (u i * z))
      (ofScalars K (Winner.series (Moments.hasseRow U d u w))) 0 (ENNReal.ofReal ρ) := by
  refine ⟨?_, ENNReal.ofReal_pos.mpr hr, ?_⟩
  · rw [ENNReal.ofReal_eq_coe_nnreal hr.le]
    refine le_radius_of_bound _ (∑ i ∈ U, ∑ h ∈ range (d i), ‖w h i‖) fun j => ?_
    rw [ofScalars_norm, NNReal.coe_mk, Winner.series, Factorial.norm_div hp hr hr1 hrad]
    refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr.le hr1.le)).trans ?_
    unfold Moments.hasseRow
    refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun h _ => ?_)
    rw [smul_eq_mul, norm_mul, norm_mul, norm_pow]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _)
      (IsUltrametricDist.norm_natCast_le_one K _)).trans (pow_le_one₀ (norm_nonneg _) (hu i hi))
  · intro z hz
    rw [zero_add]
    simp only [ofScalars_apply_eq, smul_eq_mul]
    exact Expansion.hasSum hp hr hr1 hrad U d u w hu z
      ((norm_lt_iff hr z).mp (mem_eball_zero_iff.mp hz))

/-- Hasse vanishing to order `l` is equivalent to the same lower bound for
the analytic order of the exponential polynomial at an interior point. -/
theorem hasse_iff (hp : p.Prime) (hr : 0 < ρ) (hr1 : ρ < 1)
    (hrad : ρ ^ (p - 1) = ‖(p : K)‖) (U : Finset ℕ) (d : ℕ → ℕ)
    (u : ℕ → K) (w : ℕ → ℕ → K) (hu : ∀ i ∈ U, ‖u i‖ ≤ 1)
    (x : K) (hx : ‖x‖ < ρ) (l : ℕ) :
    (∀ h < l, Strassmann.hasse (Winner.series (Moments.hasseRow U d u w)) x h = 0) ↔
      (l : ℕ∞) ≤ analyticOrderAt (fun z : K => ∑ i ∈ U,
        (∑ h ∈ range (d i), w h i * z ^ h / (h.factorial : K)) * NormedSpace.exp (u i * z)) x :=
  (le_order_iff (powerSeries hp hr hr1 hrad U d u w hu) x hx l).symm

/-- A nonzero moment is equivalent to nonvanishing somewhere on the open
disk. Uniqueness of the expansion at zero proves the forward implication. -/
theorem nonzero_iff (hp : p.Prime) (hr : 0 < ρ) (hr1 : ρ < 1)
    (hrad : ρ ^ (p - 1) = ‖(p : K)‖) (U : Finset ℕ) (d : ℕ → ℕ)
    (u : ℕ → K) (w : ℕ → ℕ → K) (hu : ∀ i ∈ U, ‖u i‖ ≤ 1) :
    (∃ j, Moments.hasseRow U d u w j ≠ 0) ↔
      ∃ x : K, ‖x‖ < ρ ∧ (∑ i ∈ U,
        (∑ h ∈ range (d i), w h i * x ^ h / (h.factorial : K)) * NormedSpace.exp (u i * x)) ≠ 0 := by
  constructor
  · rintro ⟨j, hj⟩
    by_contra! hz
    have hzero : ofScalars K (Winner.series (Moments.hasseRow U d u w)) = 0 := by
      apply (powerSeries hp hr hr1 hrad U d u w hu).hasFPowerSeriesAt.eq_zero_of_eventually
      filter_upwards [Metric.ball_mem_nhds (0 : K) hr] with x hx
      exact hz x (by simpa [Metric.mem_ball] using hx)
    have heq := congrFun ((ofScalars_series_eq_zero K).mp hzero) j
    exact div_ne_zero hj (Nat.cast_ne_zero.mpr j.factorial_ne_zero) heq
  · rintro ⟨x, hx, hne⟩
    by_contra! hz
    apply hne
    rw [← Expansion.eval hp hr hr1 hrad U d u w hu x hx]
    simp [Winner.series, hz]

/-- Every finite Hasse count on the disk is exactly a finite count with
multiplicities bounded by the analytic orders, and conversely. -/
theorem openCounts_eq (hp : p.Prime) (hr : 0 < ρ) (hr1 : ρ < 1)
    (hrad : ρ ^ (p - 1) = ‖(p : K)‖) (U : Finset ℕ) (d : ℕ → ℕ)
    (u : ℕ → K) (w : ℕ → ℕ → K) (hu : ∀ i ∈ U, ‖u i‖ ≤ 1) :
    Strassmann.openCounts (Winner.series (Moments.hasseRow U d u w)) ρ =
      {k | ∃ (s : Finset K) (l : K → ℕ), (∀ x ∈ s, ‖x‖ < ρ) ∧
        (∀ x ∈ s, (l x : ℕ∞) ≤ analyticOrderAt (fun z : K => ∑ i ∈ U,
          (∑ h ∈ range (d i), w h i * z ^ h / (h.factorial : K)) * NormedSpace.exp (u i * z)) x) ∧
        ∑ x ∈ s, l x = k} := by
  ext k
  constructor
  · rintro ⟨s, l, hs, hvan, heq⟩
    refine ⟨s, l, hs, fun x hx => ?_, heq⟩
    exact (hasse_iff hp hr hr1 hrad U d u w hu x (hs x hx) (l x)).mp (hvan x hx)
  · rintro ⟨s, l, hs, hord, heq⟩
    refine ⟨s, l, hs, fun x hx => ?_, heq⟩
    exact (hasse_iff hp hr hr1 hrad U d u w hu x (hs x hx) (l x)).mpr (hord x hx)

end Expo.AnalyticOrder
