import OAI.NumberTheory.PiExponent.Analysis.FormalLogTruncation
import JetsSeparatedSeries

/-! Coefficient form of weighted substitution at marked tuples. -/
namespace PiClose
open MvPowerSeries OAI.PiExponent
noncomputable section
variable {σ τ : Type*}

theorem weighted_substitution (v : σ → ℚ) (q : τ → ℚ)
    (hv : ∀ i, 0 ≤ v i) (hq : ∀ i, 0 ≤ q i)
    (a : σ → MvPowerSeries τ ℂ) (ha : HasSubst a)
    (h : ∀ i d, Finsupp.weight q d < v i → coeff d (a i) = 0)
    (H : ℚ) (f : MvPowerSeries σ ℂ)
    (hf : ∀ d, Finsupp.weight v d < H → coeff d f = 0) :
    ∀ d, Finsupp.weight q d < H → coeff d (subst a f) = 0 :=
  FormalLogTruncation.subst_mem_rationalWeightedIdeal v q hv hq a ha h H f hf

theorem weighted_one_variable (q : τ → ℚ) (k : τ) (H : ℚ) (f : PowerSeries ℂ)
    (hf : ∀ n : ℕ, n * q k < H → PowerSeries.coeff n f = 0) :
    ∀ d, Finsupp.weight q d < H → coeff d (f.toMvPowerSeries k) = 0 := by
  classical
  intro d hd
  rw [coeff_one_variable]
  split_ifs with he
  · apply hf
    rw [he,Finsupp.weight_single,nsmul_eq_mul] at hd
    exact hd
  rfl

theorem weighted_separated_sum [Fintype τ] (q : τ → ℚ) (H : ℚ) (f : τ → PowerSeries ℂ)
    (hf : ∀ k (n : ℕ), n * q k < H → PowerSeries.coeff n (f k) = 0) :
    ∀ d, Finsupp.weight q d < H →
      coeff d (∑ k, (f k).toMvPowerSeries k) = 0 := by
  intro d hd
  rw [map_sum]
  exact Finset.sum_eq_zero fun k _ => weighted_one_variable q k H (f k) (hf k) d hd

theorem weighted_contact_sum [Fintype τ] (μ : τ → ℚ) (hp : ∀ i, 0 < μ i)
    (H : ℚ) (f : τ → PowerSeries ℂ)
    (hf : ∀ k (n : ℕ), (n:ℚ) < H * μ k → PowerSeries.coeff n (f k) = 0) :
    ∀ d, Finsupp.weight (fun i => 1/μ i) d < H →
      coeff d (∑ k, (f k).toMvPowerSeries k) = 0 := by
  apply weighted_separated_sum
  intro k n hn
  rw [← mul_div_assoc,mul_one] at hn
  exact hf k n ((div_lt_iff₀ (hp k)).mp hn)

#print axioms weighted_substitution
#print axioms weighted_contact_sum
end
end PiClose
