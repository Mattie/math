module

public import ThinGolden
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace Thin

private theorem quadratic_liouville_pair
    (σ τ : GoldenField →+* ℝ)
    (hnorm : ∀ z : GoldenOrder, σ (goldenOrderIncl z) * τ (goldenOrderIncl z) = (z.norm : ℝ))
    (a : GoldenField) (hirr : Irrational (σ a)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : ℤ) (v : ℕ), 0 < v →
      |σ a - (u : ℝ) / (v : ℝ)| ≤ 1 →
        C ≤ |σ a - (u : ℝ) / (v : ℝ)| * (v : ℝ)^2 := by
  obtain ⟨D, hD, z, hz⟩ := golden_order_denominator a
  let T := 1 + |τ a - σ a|
  have hT : 0 < T := by dsimp [T]; positivity
  have hDr : 0 < (D : ℝ) := by exact_mod_cast hD
  let C : ℝ := 1 / ((D : ℝ)^2 * T)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun u v hv hclose => ?_⟩
  have hVr : 0 < (v : ℝ) := by exact_mod_cast hv
  let w : GoldenOrder := (v : GoldenOrder) * z - (D : GoldenOrder) * (u : GoldenOrder)
  have hw (f : GoldenField →+* ℝ) :
      f (goldenOrderIncl w) = (D : ℝ) * (v : ℝ) * (f a - (u : ℝ) / (v : ℝ)) := by
    dsimp only [w]
    simp only [map_sub, map_mul, map_natCast, map_intCast, hz]
    field_simp [hVr.ne']
  have hσ : σ a - (u : ℝ) / (v : ℝ) ≠ 0 := sub_ne_zero.mpr (hirr.ne_rational u v)
  have hwa : goldenOrderIncl w ≠ 0 := by
    intro hw0
    have h := hw σ
    rw [hw0, map_zero] at h
    exact (mul_ne_zero (mul_ne_zero hDr.ne' hVr.ne') hσ) h.symm
  have hnz : w.norm ≠ 0 := by
    intro h
    have he := hnorm w
    rw [h, Int.cast_zero] at he
    exact (mul_ne_zero ((map_ne_zero σ).mpr hwa) ((map_ne_zero τ).mpr hwa)) he
  have hnOne : 1 ≤ |(w.norm : ℝ)| := by
    rw [← Int.cast_abs, ← Int.cast_one (R := ℝ)]
    exact_mod_cast (show (1 : ℤ) ≤ |w.norm| by have := abs_pos.mpr hnz; omega)
  have hprod :
      |(w.norm : ℝ)| =
        ((D : ℝ) * (v : ℝ))^2 * (|σ a - (u : ℝ) / (v : ℝ)| *
          |τ a - (u : ℝ) / (v : ℝ)|) := by
    rw [← hnorm w, hw σ, hw τ]
    simp only [abs_mul, abs_of_nonneg hDr.le, abs_of_nonneg hVr.le]
    ring
  have ht : |τ a - (u : ℝ) / (v : ℝ)| ≤ T := by
    rw [show τ a - (u : ℝ) / (v : ℝ) =
      (τ a - σ a) + (σ a - (u : ℝ) / (v : ℝ)) by ring]
    have h := abs_add_le (τ a - σ a) (σ a - (u : ℝ) / (v : ℝ))
    dsimp [T]
    linarith
  have hh := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ ((D : ℝ) * (v : ℝ))^2 * |σ a - (u : ℝ) / (v : ℝ)| by positivity)
  have hlow : 1 ≤ ((D : ℝ)^2 * T) *
      (|σ a - (u : ℝ) / (v : ℝ)| * (v : ℝ)^2) := by
    calc
      1 ≤ |(w.norm : ℝ)| := hnOne
      _ = (((D : ℝ) * (v : ℝ))^2 * |σ a - (u : ℝ) / (v : ℝ)|) *
          |τ a - (u : ℝ) / (v : ℝ)| := by rw [hprod]; ring
      _ ≤ _ := hh.trans_eq (by ring)
  exact (div_le_iff₀ (mul_pos (sq_pos_of_pos hDr) hT)).mpr (by rwa [mul_comm])

private theorem not_mem_of_exceptional
    (σ τ : GoldenField →+* ℝ)
    (hnorm : ∀ z : GoldenOrder, σ (goldenOrderIncl z) * τ (goldenOrderIncl z) = (z.norm : ℝ))
    {ξ ν : ℝ} (hirr : Irrational ξ) (hν : 2 < ν)
    (hex : ∀ V : ℕ, ∃ (u : ℤ) (v : ℕ), V ≤ v ∧ 0 < v ∧
      |ξ - (u : ℝ)/(v : ℝ)| < (v : ℝ)^(-ν)) :
    ξ ∉ Set.range σ := by
  rintro ⟨a, rfl⟩
  obtain ⟨C, hC, hlow⟩ := quadratic_liouville_pair σ τ hnorm a hirr
  let e := 2 - ν
  have he : e < 0 := by dsimp [e]; linarith
  obtain ⟨V, hV⟩ := exists_nat_gt (C^(e⁻¹))
  obtain ⟨u, v, hVv, hv, happ⟩ := hex V
  have hv₁ : 1 ≤ (v : ℝ) := by exact_mod_cast hv
  have hv₀ : 0 < (v : ℝ) := by exact_mod_cast hv
  have hclose := happ.le.trans (Real.rpow_le_one_of_one_le_of_nonpos hv₁ (by linarith))
  have hcl := hlow u v hv hclose
  have hdecay : (v : ℝ)^e < C := by
    have h : C^(e⁻¹) < (v : ℝ) := hV.trans_le (by exact_mod_cast hVv)
    have h' := Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos hC _) h he
    simpa only [Real.rpow_inv_rpow hC.le he.ne] using h'
  have h := mul_lt_mul_of_pos_right happ (sq_pos_of_pos hv₀)
  have hid : ((v : ℝ)^(-ν)) * (v : ℝ)^2 = (v : ℝ)^e := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hv₀]
    congr 1
    norm_num [e]
    ring
  rw [hid] at h
  exact (lt_irrefl C) (hcl.trans_lt (h.trans hdecay))

/-- An irrational real number with arbitrarily large exceptional
denominators for an exponent greater than two lies in neither real
embedding of the golden quadratic field. -/
theorem golden_not_mem_of_exceptional {ξ ν : ℝ} (hirr : Irrational ξ) (hν : 2 < ν)
    (hex : ∀ V : ℕ, ∃ (u : ℤ) (v : ℕ), V ≤ v ∧ 0 < v ∧
      |ξ - (u : ℝ)/(v : ℝ)| < (v : ℝ)^(-ν)) :
    ξ ∉ Set.range goldenEmbPlus ∧ ξ ∉ Set.range goldenEmbMinus :=
  ⟨not_mem_of_exceptional goldenEmbPlus goldenEmbMinus golden_norm_of_order hirr hν hex,
   not_mem_of_exceptional goldenEmbMinus goldenEmbPlus
    (fun z => (mul_comm ..).trans (golden_norm_of_order z)) hirr hν hex⟩

end Thin
