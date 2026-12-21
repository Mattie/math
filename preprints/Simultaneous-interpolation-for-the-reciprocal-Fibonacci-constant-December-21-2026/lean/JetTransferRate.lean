module

public import JetMap
public import JetRates
public import JetRational
public import JetMatch

@[expose] public section

open Filter Polynomial
open scoped PowerSeries Topology

namespace Thin

theorem transferSlope_geometric_real (q : ℝ) (a b c d : ℝ[X]) (D : ℕ)
    (hq : |q| < 1) (hD : X^D ∣ a*d-b*c) (hd : d.coeff 0 ≠ 0) :
    ∃ R > 0, ∀ n, |PowerSeries.coeff n (transferSlope q a b c d)| ≤ R^n := by
  have hb := PowerSeries.X_pow_dvd_iff.mp (transferSeriesB_order a b c d hD)
  exact jetSlope_geometric_bound q (transferSeriesA c d) (transferSeriesB a b c d)
    (transferSeriesC b d) D hq hb (transferSeries_geometric a b c d hd)

theorem transferSlope_quadratic_real (φ q : ℝ) (a b c d : ℝ[X]) (D : ℕ)
    (hφ : 1 < φ) (hD : 0 < D) (hq : |q| = φ^2)
    (hb : X^D ∣ a*d-b*c) (hd : d.coeff 0 ≠ 0) :
    ∃ R > 0, ∀ n, |PowerSeries.coeff n (transferSlope q a b c d)| ≤
      R^n * jetQuadraticWeight φ D n := by
  have hB := PowerSeries.X_pow_dvd_iff.mp (transferSeriesB_order a b c d hb)
  exact jetSlope_quadratic_bound φ q (transferSeriesA c d) (transferSeriesB a b c d)
    (transferSeriesC b d) D hφ hD hq hB (transferSeries_geometric a b c d hd)

variable {K : Type*} [Field K]

private theorem jetPoly_dvd_map (σ : K →+* ℝ) {p q : K[X]} (h : p ∣ q) :
    p.map σ ∣ q.map σ := by
  obtain ⟨z, hz⟩ := h
  exact ⟨z.map σ, by rw [hz, Polynomial.map_mul]⟩

theorem transferSlope_geometric_mapped (σ : K →+* ℝ) (q : K) (a b c d : K[X]) (D : ℕ)
    (hq : |σ q| < 1) (hD : X^D ∣ a*d-b*c) (hd : d.coeff 0 ≠ 0) :
    ∃ R > 0, ∀ n, |PowerSeries.coeff n (PowerSeries.map σ (transferSlope q a b c d))| ≤ R^n := by
  rw [transferSlope_map σ q a b c d hd]
  have hdet : X^D ∣ a.map σ*d.map σ-b.map σ*c.map σ := by
    have h : (X^D : K[X]).map σ ∣ (a*d-b*c).map σ :=
      jetPoly_dvd_map σ hD
    simpa only [Polynomial.map_X, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_sub] using h
  have hd0 : (d.map σ).coeff 0 ≠ 0 := by simp [hd]
  exact transferSlope_geometric_real (σ q) (a.map σ) (b.map σ) (c.map σ) (d.map σ) D hq hdet hd0

theorem transferSlope_quadratic_mapped (σ : K →+* ℝ) (φ : ℝ) (q : K) (a b c d : K[X]) (D : ℕ)
    (hφ : 1 < φ) (hD : 0 < D) (hq : |σ q| = φ^2)
    (hb : X^D ∣ a*d-b*c) (hd : d.coeff 0 ≠ 0) :
    ∃ R > 0, ∀ n, |PowerSeries.coeff n (PowerSeries.map σ (transferSlope q a b c d))| ≤
      R^n * jetQuadraticWeight φ D n := by
  rw [transferSlope_map σ q a b c d hd]
  have hdet : X^D ∣ a.map σ*d.map σ-b.map σ*c.map σ := by
    have h : (X^D : K[X]).map σ ∣ (a*d-b*c).map σ :=
      jetPoly_dvd_map σ hb
    simpa only [Polynomial.map_X, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_sub] using h
  have hd0 : (d.map σ).coeff 0 ≠ 0 := by simp [hd]
  exact transferSlope_quadratic_real φ (σ q) (a.map σ) (b.map σ) (c.map σ) (d.map σ) D
    hφ hD hq hdet hd0

theorem transferSlope_matches_mapped
    (σ : K →+* ℝ) (q : K) (a b c d : K[X]) (D : ℕ) (sample slope : ℕ → ℝ)
    (hq : |σ q| < 1) (hy : Tendsto sample atTop (𝓝 0))
    (hscale : ∀ n, sample (n+1) = σ q*sample n)
    (hD : 0 < D) (hb : X ∣ b) (hc : X ∣ c) (hdet : X^D ∣ a*d-b*c) (hd : d.coeff 0 ≠ 0)
    (hRaw : ∀ᶠ n in atTop, |slope n| ≤ 1 ∧
      (c.map σ).eval (sample n)+(d.map σ).eval (sample n)*slope n =
        ((a.map σ).eval (sample n)+(b.map σ).eval (sample n)*slope n)*slope (n+1)) :
    ∀ᶠ n in atTop, jetEval (PowerSeries.map σ (transferSlope q a b c d)) (sample n) = slope n := by
  have hb' : X ∣ b.map σ := by
    have h : (X : K[X]).map σ ∣ b.map σ := jetPoly_dvd_map σ hb
    simpa only [Polynomial.map_X] using h
  have hc' : X ∣ c.map σ := by
    have h : (X : K[X]).map σ ∣ c.map σ := jetPoly_dvd_map σ hc
    simpa only [Polynomial.map_X] using h
  have hdet' : X^D ∣ a.map σ*d.map σ-b.map σ*c.map σ := by
    have h : (X^D : K[X]).map σ ∣ (a*d-b*c).map σ :=
      jetPoly_dvd_map σ hdet
    simpa only [Polynomial.map_X, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_sub] using h
  have hd' : (d.map σ).coeff 0 ≠ 0 := by simp [hd]
  have hq' := jet_pow_ne_one (σ q) hq.ne
  have hGeo := transferSlope_geometric_mapped σ q a b c d D hq hdet hd
  rw [transferSlope_map σ q a b c d hd] at hGeo ⊢
  have hb0 : (b.map σ).eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero]
    exact X_pow_dvd_iff.mp (by simpa only [pow_one] using hb') 0 Nat.zero_lt_one
  have hdet0 : (a.map σ).eval 0*(d.map σ).eval 0-(b.map σ).eval 0*(c.map σ).eval 0 = 0 := by
    rw [← eval_mul, ← eval_mul, ← eval_sub, ← coeff_zero_eq_eval_zero]
    exact X_pow_dvd_iff.mp hdet' 0 hD
  exact jetEval_matches_tail (σ q) (a.map σ) (b.map σ) (c.map σ) (d.map σ) _
    sample slope hy hscale hb0 (by simpa only [← coeff_zero_eq_eval_zero] using hd') hdet0
    (transferSlope_formal (σ q) hq' hD hc' hb' hdet' hd')
    (transferSlope_const ..) hGeo hRaw

end Thin
