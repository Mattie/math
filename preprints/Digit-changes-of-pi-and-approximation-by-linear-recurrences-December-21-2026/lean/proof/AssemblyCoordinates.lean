import AssemblyLog
import BasesAuxiliary

/-! Jet parameters at an image centre of a product of curves. Use the
formal logarithm s as the first parameter, as in Proposition 15. -/
namespace PiClose
open MvPowerSeries
noncomputable section
variable {ι : Type*} {d : ℕ}

def branchLog (f : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.subst (f-1) (PowerSeries.log ℂ)

theorem sumExp_log {f : MvPowerSeries ι ℂ} (hf : constantCoeff f = 1) :
    PowerSeries.subst (seriesLog f) (PowerSeries.exp ℂ) = f := by
  have h : PowerSeries.HasSubst (f-1) := PowerSeries.HasSubst.of_constantCoeff_zero
    (by simp [hf])
  unfold seriesLog
  rw [← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.log h,
    PowerSeries.subst_exp_log, PowerSeries.subst_add h, PowerSeries.subst_X h]
  rw [← PowerSeries.coe_substAlgHom h, map_one, add_sub_cancel]

theorem const_of_weight {σ τ : Type*} [Finite σ]
    {q : τ → ℚ} {v : σ → ℚ} (hv : ∀ i, 0 < v i)
    (a : σ → MvPowerSeries τ ℂ)
    (ha : ∀ i b, Finsupp.weight q b < v i → coeff b (a i) = 0) : HasSubst a := by
  apply hasSubst_of_constantCoeff_zero
  intro i
  rw [← coeff_zero_eq_constantCoeff]
  exact ha i 0 (by simpa using hv i)

theorem basesDegree_eq_weight (v : Fin d → ℚ) (b : Fin d →₀ ℕ) :
    basesDegree v b = (Finsupp.weight v b : ℚ) := by
  rw [basesDegree,Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp)]
  simp only [nsmul_eq_mul,Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast,mul_comm]

/-- Prescribe the auxiliary polynomial jet in the coordinate system of
the descending basis. The matrix L writes the ascending basis in it. -/
def ordinaryImageJet (L : Fin d → Fin d → ℂ) (c : Fin d → ℂ) :
    MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPowerSeries (Fin d) ℂ :=
  MvPolynomial.aeval fun j => ∑ i, C (L j i) * (C (c i) + X i)

def fullImageJet (L : Fin d → Fin d → ℂ) (c : Fin d → ℂ) :
    MvPolynomial (Fin (d+1)) ℂ →ₐ[ℂ] MvPowerSeries (Fin (d+1)) ℂ :=
  MvPolynomial.aeval (Fin.cons ((PowerSeries.exp ℂ).toMvPowerSeries 0)
    (fun j => ∑ i, C (L j i) * (C (c i) + X i.succ + X 0)))

theorem weighted_aeval {σ : Type*} [Finite σ]
    (v : Fin d → ℚ) (q : ι → ℚ) (hv : ∀ i, 0 < v i) (hq : ∀ i, 0 ≤ q i)
    (a : Fin d → MvPowerSeries ι ℂ)
    (ha : ∀ i b, Finsupp.weight q b < v i → coeff b (a i) = 0)
    (A : MvPolynomial σ ℂ →ₐ[ℂ] MvPowerSeries (Fin d) ℂ)
    (B : σ → MvPowerSeries ι ℂ)
    (he : ∀ i, subst a (A (MvPolynomial.X i)) = B i)
    (p : MvPolynomial σ ℂ) (β N : ℚ)
    (hp : ∀ b, basesDegree v b < (β : ℝ)*N → coeff b (A p) = 0) :
    ∀ b, Finsupp.weight q b < β*N → coeff b (MvPolynomial.aeval B p) = 0 := by
  let hs := const_of_weight hv a ha
  have hh : (substAlgHom hs).comp A = MvPolynomial.aeval B := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,substAlgHom_apply,he,MvPolynomial.aeval_X]
  rw [← hh,AlgHom.comp_apply,substAlgHom_apply]
  apply weighted_substitution v q (fun i => (hv i).le) hq a hs ha
  intro b hb
  apply hp
  rw [basesDegree_eq_weight]
  exact_mod_cast hb

theorem sum_lift_linear [Fintype ι] (L : Fin d → Fin d → ℂ)
    (x : ι → Fin d → PowerSeries ℂ) (z : ι → Fin d → PowerSeries ℂ)
    (hx : ∀ k j, z k j = ∑ i, PowerSeries.C (L j i) * x k i) (j : Fin d) :
    ∑ i, C (L j i) * ∑ k, (x k i).toMvPowerSeries k =
     ∑ k, (z k j).toMvPowerSeries k := by
  simp_rw [hx,map_sum,map_mul,PowerSeries.toMvPowerSeries_C,Finset.mul_sum]
  rw [Finset.sum_comm]

#print axioms weighted_aeval
end
end PiClose
