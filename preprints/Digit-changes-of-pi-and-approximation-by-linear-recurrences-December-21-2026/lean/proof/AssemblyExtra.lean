import AssemblyContact

namespace PiClose
noncomputable section

/-- The extra logarithm inherits the contact order of Y-1. -/
theorem branchLog_van {H : ℚ} {y : PowerSeries ℂ} (hy : PowerSeries.constantCoeff y = 1)
    (h : ∀ n : ℕ, (n:ℚ) < H → PowerSeries.coeff n (y-1) = 0) :
    ∀ n : ℕ, (n:ℚ) < H → PowerSeries.coeff n (branchLog y) = 0 := by
  intro n hn
  have h1 : PowerSeries.order (y-1) ≤ PowerSeries.order (branchLog y) :=
    PowerSeries.le_order_subst_right' (by simp [hy]) PowerSeries.constantCoeff_log
  have h2 : (↑(n+1) : ℕ∞) ≤ PowerSeries.order (y-1) := by
    refine PowerSeries.nat_le_order _ (n+1) fun i hi => h i ?_
    exact lt_of_le_of_lt (by exact_mod_cast (Nat.le_of_lt_succ hi)) hn
  exact PowerSeries.coeff_of_lt_order n
    (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n) (h2.trans h1))

/-- At a missing additive index the nonconstant coefficients of the given
jet parameter are precisely minus those of the logarithm. -/
theorem branchLog_missing {H : ℚ} {y : PowerSeries ℂ} (hy : PowerSeries.constantCoeff y = 1)
    (c : ℂ) (h : ∀ n : ℕ, (n:ℚ) < H →
      PowerSeries.coeff n (0 - PowerSeries.C c - branchLog y) = 0) :
    ∀ n : ℕ, (n:ℚ) < H → PowerSeries.coeff n (branchLog y) = 0 := by
  intro n hn
  by_cases h0 : n = 0
  · rw [h0,PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_logOf hy
  have hi := h n hn
  simpa [map_sub,PowerSeries.coeff_C,h0] using hi

theorem branchLog_extra {m : ℕ} (I : Finset (Fin m)) (u x : Fin m → ℚ)
    (κ μ : ℚ) (c : Fin m → ℂ) (z : Fin m → PowerSeries ℂ)
    (y : PowerSeries ℂ) (hy : PowerSeries.constantCoeff y = 1)
    (ht : ∀ n : ℕ, (n:ℚ) < κ * μ → PowerSeries.coeff n (y-1) = 0)
    (hz : ∀ i, i ∉ I → z i = 0)
    (h : ∀ i (n : ℕ), (n:ℚ) < u i*x i*μ →
      PowerSeries.coeff n (z i - PowerSeries.C (c i) - branchLog y) = 0) :
    ∀ n : ℕ, (n:ℚ) < basesExtraWeight u x κ I * μ →
      PowerSeries.coeff n (branchLog y) = 0 := by
  unfold basesExtraWeight
  split_ifs with hm
  · let i := (Finset.univ \ I).max' hm
    have hi : i ∉ I := (Finset.mem_sdiff.mp (Finset.max'_mem _ hm)).2
    apply branchLog_missing hy (c i)
    simpa only [hz i hi] using h i
  exact branchLog_van hy ht

#print axioms branchLog_extra
end
end PiClose
