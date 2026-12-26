import JetsCurveGap

namespace PiClose

/-- The ordinary part of Proposition 15. -/
theorem ordinaryProductInterpolation : OrdinaryProductInterpolation := by
  intro m K hm _ a ha x u c h
  obtain ⟨β, hβ⟩ := bases_choose_ordinary_beta h
  have hmargin : (1 : ℝ) < (c : ℝ) * (β : ℝ) := by
    have hq := (div_lt_iff₀ h.slope_pos).mp hβ.above
    exact_mod_cast (show (1 : ℚ) < c * β by simpa [mul_comm] using hq)
  exact blowup_ordinary_interpolation_of_gap a (blowup_jetCentres_injective hm a ha)
    h.weight_pos (fun i => mul_pos (bases_u_pos h i) (h.weight_pos i))
    h.slope_pos hmargin (blowup_ordinary_product_gap hm a ha h hβ)

/-- The full logarithmic part of Proposition 15. -/
theorem fullProductInterpolation : FullProductInterpolation := by
  intro m K hm _ a ha x u w κ c h hf
  obtain ⟨β, hβ⟩ := bases_choose_full_beta h hf
  have hmargin : (1 : ℝ) < (c : ℝ) * (β : ℝ) := by
    have hq := (div_lt_iff₀ h.slope_pos).mp hβ.above
    exact_mod_cast (show (1 : ℚ) < c * β by simpa [mul_comm] using hq)
  exact blowup_full_interpolation_of_gap a (blowup_jetCentres_injective hm a ha)
    (productDegreeWeight_pos h hf.w_pos) (productJetWeight_pos hf.κ_pos h)
    h.slope_pos hmargin (blowup_full_product_gap hm a ha h hf hβ)

#print axioms ordinaryProductInterpolation
#print axioms fullProductInterpolation

end PiClose
