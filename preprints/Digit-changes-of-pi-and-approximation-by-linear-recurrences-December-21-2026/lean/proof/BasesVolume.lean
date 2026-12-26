import BasesBeta

namespace PiClose

open scoped BigOperators

variable {m K : ℕ} {x u : Fin m → ℚ} {c w κ β : ℚ}
variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
variable {v : Fin m → V} {I B E : Finset (Fin m)}

theorem bases_card_eq (hb : IsGreedyBasis (K := 𝕜) v I B)
    (he : IsDescendingGreedyBasis (𝕜 := 𝕜) v I E) : B.card = E.card := by
  have hspan : columnSpan (K := 𝕜) v E = columnSpan v I := he.span_eq
  rw [← greedy_finrank hb.indep, ← greedy_finrank (ι := Fin m) he.indep, hb.span_eq, hspan]

theorem bases_weight_product (h : ProductGap m K x u c)
    (hb : IsGreedyBasis (K := 𝕜) v I B)
    (he : IsDescendingGreedyBasis (𝕜 := 𝕜) v I E)
    (hv : ∀ i ∈ I, v i ≠ 0) {z : ℚ}
    (hz : (∏ i ∈ Finset.univ \ I, c * u i) ≤ z) :
    (c ^ m * ∏ i, u i) * (∏ i ∈ B, x i) ≤
      (c ^ B.card * ∏ i ∈ E, (u i * x i)) * z := by
  have hr := greedy_weight_ratio hb he hv (fun i => (x i : ℝ)) (fun i => ((c * u i : ℚ) : ℝ))
    (fun i => by exact_mod_cast h.weight_pos i) (fun i => by exact_mod_cast (h.ratio i).le)
    (fun i j hij => by exact_mod_cast bases_gap h i j hij)
  have hr' : (∏ i ∈ I \ E, c * u i) ≤ (∏ i ∈ E, x i) / ∏ i ∈ B, x i := by exact_mod_cast hr
  have hB : 0 < ∏ i ∈ B, x i := Finset.prod_pos (fun i _ => h.weight_pos i)
  have hE : 0 < ∏ i ∈ E, x i := Finset.prod_pos (fun i _ => h.weight_pos i)
  have hp : ∀ i, 0 < c * u i := fun i => zero_lt_one.trans (h.ratio i)
  have hz0 := (Finset.prod_pos (fun i _ => hp i)).le.trans hz
  have hEsub : E ⊆ I := he.subset
  have hpart₁ := Finset.prod_sdiff (f := fun i => c * u i) hEsub
  have hpart₂ := Finset.prod_sdiff (f := fun i => c * u i) (Finset.subset_univ I)
  have hprod : (∏ i ∈ E, c * u i) * (∏ i ∈ I \ E, c * u i) *
      (∏ i ∈ Finset.univ \ I, c * u i) = c ^ m * ∏ i, u i := by
    rw [mul_comm (∏ i ∈ E, c * u i), hpart₁,
      mul_comm (∏ i ∈ I, c * u i), hpart₂, Finset.prod_mul_distrib]
    simp
  rw [← hprod]
  have hpow : (c ^ B.card * ∏ i ∈ E, (u i * x i)) =
      (∏ i ∈ E, c * u i) * (∏ i ∈ E, x i) := by
    simp only [Finset.prod_mul_distrib, Finset.prod_const, bases_card_eq hb he]
    ring
  rw [hpow]
  calc
    _ = (∏ i ∈ E, c * u i) *
        (((∏ i ∈ I \ E, c * u i) * (∏ i ∈ B, x i)) *
          (∏ i ∈ Finset.univ \ I, c * u i)) := by ring
    _ ≤ (∏ i ∈ E, c * u i) * ((∏ i ∈ E, x i) * z) := by
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg (fun i _ => (hp i).le))
      exact mul_le_mul ((le_div_iff₀ hB).mp hr') hz
        (Finset.prod_nonneg (fun i _ => (hp i).le)) hE.le
    _ = _ := by ring

theorem bases_ordinary_volume (h : ProductGap m K x u c) (hβ : BasesOrdinaryBeta m K u c β)
    (hb : IsGreedyBasis (K := 𝕜) v Finset.univ B)
    (he : IsDescendingGreedyBasis (𝕜 := 𝕜) v Finset.univ E) (hv : ∀ i, v i ≠ 0) :
    ((B.card : ℕ) : ℚ) * K * β ^ B.card * (∏ i ∈ B, x i) < ∏ i ∈ E, (u i * x i) := by
  have hprod := bases_weight_product h hb he (fun i _ => hv i)
    (z := 1) (by simp)
  rw [mul_one] at hprod
  have hn : B.card ≤ m := by simpa using Finset.card_le_univ B
  have hβc : 1 ≤ c * β := by
    have hx := (div_lt_iff₀ h.slope_pos).mp hβ.above
    simpa [mul_comm] using hx.le
  have hpow := pow_le_pow_right₀ hβc (show B.card ≤ m + 1 by omega)
  have hB : 0 < ∏ i ∈ B, x i := Finset.prod_pos (fun i _ => h.weight_pos i)
  have hparam : (B.card : ℚ) * K * (c * β) ^ B.card < c ^ m * ∏ i, u i := by
    refine lt_of_le_of_lt ?_ hβ.volume
    have hsize : (B.card : ℚ) ≤ (m + 1 : ℕ) := by exact_mod_cast (show B.card ≤ m + 1 by omega)
    gcongr
  have hlt := (mul_lt_mul_of_pos_right hparam hB).trans_le hprod
  apply (mul_lt_mul_iff_right₀ (pow_pos h.slope_pos B.card)).mp
  convert hlt using 1
  rw [mul_pow]
  ring

theorem bases_full_volume (h : ProductGap m K x u c) (hf : ProductFullVolume m K x u w κ c)
    (hβ : BasesFullBeta m K u w κ c β)
    (hb : IsGreedyBasis (K := 𝕜) v I B)
    (he : IsDescendingGreedyBasis (𝕜 := 𝕜) v I E) (hv : ∀ i ∈ I, v i ≠ 0) :
    ((B.card + 1 : ℕ) : ℚ) * K * β ^ (B.card + 1) *
      (((B.card + 1 : ℕ) : ℚ) * w * ∏ i ∈ B, x i) <
      basesExtraWeight u x κ I * ∏ i ∈ E, (u i * x i) := by
  let n := B.card + 1
  let k₀ := basesExtraWeight u x κ I
  have hprod := bases_weight_product h hb he hv (bases_omitted_weight h hf I)
  change (c ^ m * ∏ i, u i) * (∏ i ∈ B, x i) ≤
    (c ^ B.card * ∏ i ∈ E, u i * x i) * (k₀ / κ) at hprod
  have hn : B.card ≤ m := by simpa using Finset.card_le_univ B
  have hβc : 1 ≤ c * β := by
    have hx := (div_lt_iff₀ h.slope_pos).mp hβ.above
    simpa [mul_comm] using hx.le
  have hpow : (c * β) ^ n ≤ (c * β) ^ (m + 1) :=
    pow_le_pow_right₀ hβc (by dsimp [n]; omega)
  have hB : 0 < ∏ i ∈ B, x i := Finset.prod_pos (fun i _ => h.weight_pos i)
  have hparam : ((n : ℚ) ^ 2 * K * (w / κ)) * (c * β) ^ n < c ^ (m + 1) * ∏ i, u i := by
    refine lt_of_le_of_lt ?_ hβ.full_volume
    have hsize : (n : ℚ) ≤ (m + 1 : ℕ) := by exact_mod_cast (show n ≤ m + 1 by dsimp [n]; omega)
    have hwκ : 0 ≤ w / κ := div_nonneg hf.w_pos.le hf.κ_pos.le
    gcongr
  have hscaled := mul_lt_mul_of_pos_right hparam (mul_pos hf.κ_pos hB)
  have hscaledProd := mul_le_mul_of_nonneg_left hprod (mul_pos h.slope_pos hf.κ_pos).le
  have hmid : (c ^ (m + 1) * ∏ i, u i) * (κ * ∏ i ∈ B, x i) ≤
      c ^ n * (k₀ * ∏ i ∈ E, u i * x i) := by
    convert hscaledProd using 1
    · rw [pow_succ]
      ring
    · dsimp only [n]
      rw [pow_succ]
      field_simp [hf.κ_pos.ne']
  have hlt := hscaled.trans_le hmid
  change (n : ℚ) * K * β ^ n * ((n : ℚ) * w * ∏ i ∈ B, x i) <
    k₀ * ∏ i ∈ E, u i * x i
  apply (mul_lt_mul_iff_right₀ (pow_pos h.slope_pos n)).mp
  convert hlt using 1
  · rw [mul_pow]
    field_simp [hf.κ_pos.ne']


end PiClose



