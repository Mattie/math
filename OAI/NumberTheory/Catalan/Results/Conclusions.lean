-- Adapted for Lean 4.35 module visibility from OpenAI math 2c4c41bc28c6b9ea621a8ca587988cfff55c269c (Apache-2.0).
module

public import OAI.NumberTheory.Catalan.Arithmetic.FinitePlaceAssembly
public import OAI.NumberTheory.Catalan.Arithmetic.PrimeNonvanishing
public import OAI.NumberTheory.Catalan.Determinants.RealDeterminantUpper

@[expose] public section


namespace OAI

section

namespace InternalCatalan

theorem catalan_irrational :
    Irrational (∑' j : ℕ, (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ) ^ 2) := by
  change Irrational catalan
  rintro ⟨z, hz⟩
  have hfinite := (nonzeroPrimeScale_tendsto z).eventually
    (determinantRat_finite_place_threshold z)
  have hreal := (nonzeroPrimeScale_tendsto z).eventually
    eventually_realDeterminant_log_upper
  obtain ⟨k, hkfinite, hkreal⟩ := (hfinite.and hreal).exists
  have hf := hkfinite (determinantRat_nonzeroPrimeScale_ne_zero z k)
  have hr := hkreal (determinant_nonzeroPrimeScale_ne_zero hz k)
  rw [determinantRat_cast hz (nonzeroPrimeScale_prime z k).pos] at hf
  linarith [finitePlace_realPlace_threshold_gap]

end InternalCatalan

end

end OAI
