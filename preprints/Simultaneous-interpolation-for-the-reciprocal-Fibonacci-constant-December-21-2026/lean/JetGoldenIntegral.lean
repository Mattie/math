module

public import JetNormalize
public import JetIntegral
public import ThinGolden

@[expose] public section

open Polynomial
open scoped PowerSeries

namespace Thin

/-- A single integer clears all coefficients of the transfer slope after
rescaling the argument. Only the four integral transfer polynomials and
a sampled argument scale in the same order are needed. -/
theorem golden_transferSlope_integral (q : GoldenField) (hq : q ∈ Set.range goldenOrderIncl)
    (a b c d : GoldenOrder[X]) {m : ℕ}
    (hqPow : ∀ n : ℕ, 0 < n → q^n ≠ 1) (hm : 0 < m)
    (ha0 : (a.map goldenOrderIncl).coeff 0 = 0)
    (hb : X ∣ b.map goldenOrderIncl)
    (hc : X ∣ c.map goldenOrderIncl)
    (hdet : X^m ∣ (a.map goldenOrderIncl)*(d.map goldenOrderIncl) -
      (b.map goldenOrderIncl)*(c.map goldenOrderIncl))
    (hd : (d.map goldenOrderIncl).coeff 0 ≠ 0) :
    let w := transferSlope q (a.map goldenOrderIncl) (b.map goldenOrderIncl)
      (c.map goldenOrderIncl) (d.map goldenOrderIncl)
    ∃ D : ℕ, 0 < D ∧ ∀ n, ∃ z : GoldenOrder,
      goldenOrderIncl z = (D : GoldenField)^n * PowerSeries.coeff n w := by
  let S := goldenOrderIncl.range
  let a' : GoldenField⟦X⟧ := (a.map goldenOrderIncl : GoldenField[X])
  let b' : GoldenField⟦X⟧ := (b.map goldenOrderIncl : GoldenField[X])
  let c' : GoldenField⟦X⟧ := (c.map goldenOrderIncl : GoldenField[X])
  let d' : GoldenField⟦X⟧ := (d.map goldenOrderIncl : GoldenField[X])
  let w := transferSlope q (a.map goldenOrderIncl) (b.map goldenOrderIncl)
    (c.map goldenOrderIncl) (d.map goldenOrderIncl)
  have hD0 : PowerSeries.constantCoeff d' ≠ 0 := by
    change PowerSeries.constantCoeff (((d.map goldenOrderIncl : GoldenField[X]) : GoldenField⟦X⟧)) ≠ 0
    rw [Polynomial.constantCoeff_coe]
    exact hd
  obtain ⟨D, hD, z, hz⟩ := golden_order_denominator (PowerSeries.constantCoeff d')⁻¹
  refine ⟨D, hD, fun n => ?_⟩
  have hi (p : GoldenOrder[X]) (k : ℕ) :
      PowerSeries.coeff k ((p.map goldenOrderIncl : GoldenField[X]) : GoldenField⟦X⟧) ∈ S :=
    ⟨p.coeff k, by rw [Polynomial.coeff_coe, coeff_map]⟩
  have hB0 : PowerSeries.constantCoeff b' = 0 := by
    simp only [b', Polynomial.constantCoeff_coe]
    exact X_pow_dvd_iff.mp (by simpa only [pow_one] using hb) 0 Nat.zero_lt_one
  have hC0 : PowerSeries.constantCoeff c' = 0 := by
    simp only [c', Polynomial.constantCoeff_coe]
    exact X_pow_dvd_iff.mp (by simpa only [pow_one] using hc) 0 Nat.zero_lt_one
  have hA0 : PowerSeries.constantCoeff a' = 0 := by
    change PowerSeries.constantCoeff (((a.map goldenOrderIncl : GoldenField[X]) : GoldenField⟦X⟧)) = 0
    rw [Polynomial.constantCoeff_coe]
    exact ha0
  exact projective_series_denominator S (D := (D : GoldenField)) (q := q)
    (a := a') (b := b') (c := c') (d := d') (w := w)
    (⟨(D : GoldenOrder), map_natCast ..⟩ : (D : GoldenField) ∈ S) hq
    hA0 hB0 hC0 hD0
    ⟨z,hz⟩ (hi a) (hi b) (hi c) (hi d) (transferSlope_const ..)
    (transferSlope_formal q hqPow hm hc hb hdet hd) n

end Thin
