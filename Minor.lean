module

public import Targets

@[expose] public section

namespace Multiplicity

variable {p : ℕ} [hp : Fact p.Prime]

theorem inverse_norm_nat (p : ℕ) [hp : Fact p.Prime] {a : ℕ} (ha : 0 < a) :
    ‖(a : PadicComplex p)‖⁻¹ ≤ (a : ℝ) := by
  have he : ‖(a : PadicComplex p)‖ = ‖(a : ℚ_[p])‖ := by
    simpa using PadicComplex.norm_extends' p (a : ℚ_[p])
  rw [he, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast ha.ne'),
    Padic.valuation_natCast, zpow_neg, inv_inv, zpow_natCast]
  exact_mod_cast (Nat.le_of_dvd ha (pow_padicValNat_dvd (p := p) (n := a)))

/-- Equation (9) with columns 1 and f and rows 0 and i+1.
The Euler Wronskian is X times the ordinary Wronskian. -/
theorem minor_one (f : PowerSeries (PadicComplex p)) (i : ℕ) {ρ : ℝ} (hr : 0 < ρ)
    {k : ℕ} (hk : Last (PowerSeries.X * wr ![1,f]) ρ k) :
    weight f ρ (i+1) ≤ ((i+1 : ℕ) : ℝ) * weight (PowerSeries.X * wr ![1,f]) ρ k := by
  have h := hk.le (i+1)
  have eq : weight (PowerSeries.X * wr ![1,f]) ρ (i+1) =
      ‖((i+1 : ℕ) : PadicComplex p)‖ * weight f ρ (i+1) := by
    rw [weight, weight, wr_one, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      norm_mul, Nat.cast_add, Nat.cast_one]
    ac_rfl
  have hpos : 0 < ‖((i+1 : ℕ) : PadicComplex p)‖ :=
    norm_pos_iff.mpr (by exact_mod_cast Nat.succ_ne_zero i)
  calc
    _ = ‖((i+1 : ℕ) : PadicComplex p)‖⁻¹ * weight (PowerSeries.X * wr ![1,f]) ρ (i+1) := by
      rw [eq, inv_mul_cancel_left₀ hpos.ne']
    _ ≤ _ := mul_le_mul (inverse_norm_nat p (Nat.succ_pos i)) h
      (by unfold weight; positivity) (by positivity)

#print axioms ConvergesOn.exists_last
#print axioms Last.unique
#print axioms Last.mono
#print axioms Last.growth
#print axioms wr_one
#print axioms inverse_norm_nat
#print axioms minor_one

end Multiplicity
