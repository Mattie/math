import AssemblyCoordinates

/-! Pullbacks of the ordinary and full auxiliary polynomial at one marked tuple. -/
namespace PiClose
open MvPowerSeries
noncomputable section
variable {ι : Type*} [Fintype ι] {d : ℕ}

theorem contact_ordinary (μ : ι → ℚ) (hμ : ∀ k, 0 < μ k)
    (v : Fin d → ℚ) (hv : ∀ i, 0 < v i)
    (L : Fin d → Fin d → ℂ) (c : ι → Fin d → ℂ)
    (x z : ι → Fin d → PowerSeries ℂ)
    (hx : ∀ k j, z k j = ∑ i, PowerSeries.C (L j i) * x k i)
    (h : ∀ k i (n : ℕ), (n:ℚ) < v i * μ k →
      PowerSeries.coeff n (x k i - PowerSeries.C (c k i)) = 0)
    (p : MvPolynomial (Fin d) ℂ) (β N : ℚ)
    (hp : ∀ b, basesDegree v b < (β:ℝ)*N →
      coeff b (ordinaryImageJet L (fun i => ∑ k, c k i) p) = 0) :
    ∀ b, Finsupp.weight (fun k => (μ k)⁻¹) b < β*N →
      coeff b (MvPolynomial.aeval (fun j => ∑ k, (z k j).toMvPowerSeries k) p) = 0 := by
  let a : Fin d → MvPowerSeries ι ℂ := fun i =>
    ∑ k, (x k i - PowerSeries.C (c k i)).toMvPowerSeries k
  have ha (i : Fin d) : ∀ b, Finsupp.weight (fun k => (μ k)⁻¹) b < v i →
      coeff b (a i) = 0 := by
    simpa only [one_div] using weighted_contact_sum μ hμ (v i)
      (fun k => x k i - PowerSeries.C (c k i)) (fun k => h k i)
  let hs := const_of_weight hv a ha
  apply weighted_aeval v _ hv (fun k => (inv_pos.mpr (hμ k)).le) a ha _ _ _ p β N hp
  intro j
  rw [ordinaryImageJet,MvPolynomial.aeval_X, ← substAlgHom_apply hs, map_sum]
  rw [← sum_lift_linear L x z hx j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul,map_add,substAlgHom_X,substAlgHom_apply,subst_C,
    substAlgHom_apply,subst_C]
  dsimp only [a]
  simp only [map_sub,PowerSeries.toMvPowerSeries_C,Finset.sum_sub_distrib,map_sum]
  ring

def fullParameters (x : ι → Fin d → PowerSeries ℂ) (y : ι → PowerSeries ℂ)
    (c : ι → Fin d → ℂ) : Fin (d+1) → MvPowerSeries ι ℂ :=
  Fin.cons (∑ k, (branchLog (y k)).toMvPowerSeries k)
    (fun i => ∑ k, (x k i - PowerSeries.C (c k i) - branchLog (y k)).toMvPowerSeries k)

theorem full_parameters_weight (μ : ι → ℚ) (hμ : ∀ k, 0 < μ k)
    (κ : ℚ) (v : Fin d → ℚ) (c : ι → Fin d → ℂ)
    (x : ι → Fin d → PowerSeries ℂ) (y : ι → PowerSeries ℂ)
    (ht : ∀ k (n : ℕ), (n:ℚ) < κ * μ k → PowerSeries.coeff n (branchLog (y k)) = 0)
    (h : ∀ k i (n : ℕ), (n:ℚ) < v i * μ k →
      PowerSeries.coeff n (x k i - PowerSeries.C (c k i) - branchLog (y k)) = 0) :
    ∀ i b, Finsupp.weight (fun k => (μ k)⁻¹) b < (Fin.cons κ v : Fin (d+1) → ℚ) i →
      coeff b (fullParameters x y c i) = 0 := by
  intro i
  cases i using Fin.cases with
  | zero =>
    simpa only [fullParameters,Fin.cons_zero,one_div] using
      weighted_contact_sum μ hμ κ (fun k => branchLog (y k)) ht
  | succ i =>
    simpa only [fullParameters,Fin.cons_succ,one_div] using weighted_contact_sum μ hμ (v i)
      (fun k => x k i - PowerSeries.C (c k i) - branchLog (y k)) (fun k => h k i)

theorem contact_full (μ : ι → ℚ) (hμ : ∀ k, 0 < μ k)
    (κ : ℚ) (hκ : 0 < κ) (v : Fin d → ℚ) (hv : ∀ i, 0 < v i)
    (L : Fin d → Fin d → ℂ) (c : ι → Fin d → ℂ)
    (x z : ι → Fin d → PowerSeries ℂ) (y : ι → PowerSeries ℂ)
    (hx : ∀ k j, z k j = ∑ i, PowerSeries.C (L j i) * x k i)
    (hy : ∀ k, PowerSeries.constantCoeff (y k) = 1)
    (ht : ∀ k (n : ℕ), (n:ℚ) < κ * μ k → PowerSeries.coeff n (branchLog (y k)) = 0)
    (h : ∀ k i (n : ℕ), (n:ℚ) < v i * μ k →
      PowerSeries.coeff n (x k i - PowerSeries.C (c k i) - branchLog (y k)) = 0)
    (p : MvPolynomial (Fin (d+1)) ℂ) (β N : ℚ)
    (hp : ∀ b, basesDegree (Fin.cons κ v) b < (β:ℝ)*N →
      coeff b (fullImageJet L (fun i => ∑ k, c k i) p) = 0) :
    ∀ b, Finsupp.weight (fun k => (μ k)⁻¹) b < β*N →
      coeff b (MvPolynomial.aeval (Fin.cons (∏ k, (y k).toMvPowerSeries k)
        (fun j => ∑ k, (z k j).toMvPowerSeries k)) p) = 0 := by
  have hv' : ∀ i : Fin (d+1), 0 < (Fin.cons κ v : Fin (d+1) → ℚ) i := by
    intro i; cases i using Fin.cases with
    | zero => simpa using hκ
    | succ i => simpa using hv i
  let a := fullParameters x y c
  have ha := full_parameters_weight μ hμ κ v c x y ht h
  let hs := const_of_weight hv' a ha
  apply weighted_aeval _ _ hv' (fun k => (inv_pos.mpr (hμ k)).le) a ha _ _ _ p β N hp
  intro j
  rw [fullImageJet,MvPolynomial.aeval_X]
  cases j using Fin.cases with
  | zero =>
    rw [Fin.cons_zero,Fin.cons_zero, PowerSeries.subst_toMvPowerSeries hs]
    have h0 : a 0 = seriesLog (∏ k, (y k).toMvPowerSeries k) := by
      rw [log_prod_branches y hy]
      rfl
    rw [h0]
    apply sumExp_log
    rw [map_prod]
    apply Finset.prod_eq_one
    intro k _
    rw [PowerSeries.toMvPowerSeries_eq_subst, PowerSeries.constantCoeff_subst_of_constantCoeff_zero
      (by simp)]
    simpa using hy k
  | succ j =>
    rw [Fin.cons_succ,Fin.cons_succ,← substAlgHom_apply hs, map_sum,
      ← sum_lift_linear L x z hx j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul,map_add,map_add,substAlgHom_X,substAlgHom_X,substAlgHom_apply,
      subst_C, substAlgHom_apply,subst_C]
    simp only [a, fullParameters, Fin.cons_succ, Fin.cons_zero, map_sub,
      PowerSeries.toMvPowerSeries_C,Finset.sum_sub_distrib,map_sum]
    ring

#print axioms contact_full
#print axioms contact_ordinary
end
end PiClose
