import AssemblySubst
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.MvPowerSeries.Derivative

/-! The logarithmic parameter adds under multiplication of marked branches. -/
namespace PiClose
open MvPowerSeries
noncomputable section
variable {τ : Type*}

private def chainDiff (u : MvPowerSeries τ ℂ) (i : τ) (f : PowerSeries ℂ) :=
  pderiv i (PowerSeries.subst u f) -
    PowerSeries.subst u (PowerSeries.derivative f) * pderiv i u

private theorem chainDiff_step (u : MvPowerSeries τ ℂ) (hu : constantCoeff u = 0)
    (i : τ) (c : ℂ) (f : PowerSeries ℂ) :
    chainDiff u i (PowerSeries.C c + PowerSeries.X * f) = u * chainDiff u i f := by
  have hs : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero hu
  simp only [chainDiff, map_add, Derivation.leibniz, smul_eq_mul, PowerSeries.derivative_C,
    PowerSeries.derivative_X, PowerSeries.subst_add hs, PowerSeries.subst_C,
    PowerSeries.subst_mul hs, PowerSeries.subst_X hs, pderiv_C, zero_add, mul_one]
  ring

private theorem chainDiff_order (u : MvPowerSeries τ ℂ) (hu : constantCoeff u = 0)
    (i : τ) (f : PowerSeries ℂ) (n : ℕ) : n ≤ (chainDiff u i f).order := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    let c := PowerSeries.constantCoeff f
    obtain ⟨g,hg⟩ := PowerSeries.X_dvd_iff.mpr
      (show PowerSeries.constantCoeff (f - PowerSeries.C c) = 0 by simp [c])
    have e : f = PowerSeries.C c + PowerSeries.X * g := sub_eq_iff_eq_add'.mp hg
    rw [e, chainDiff_step u hu, Nat.cast_succ, add_comm]
    exact (add_le_add (one_le_order_iff_constCoeff_eq_zero.mpr hu) (ih g)).trans le_order_mul

theorem pderiv_subst_univariate (u : MvPowerSeries τ ℂ) (hu : constantCoeff u = 0)
    (i : τ) (f : PowerSeries ℂ) :
    pderiv i (PowerSeries.subst u f) =
      PowerSeries.subst u (PowerSeries.derivative f) * pderiv i u := by
  apply sub_eq_zero.mp
  change chainDiff u i f = 0
  ext d
  rw [coeff_zero]
  exact coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self d.degree)
    (chainDiff_order u hu i f (d.degree+1)))

def seriesLog (f : MvPowerSeries τ ℂ) := PowerSeries.subst (f-1) (PowerSeries.log ℂ)

theorem constantCoeff_seriesLog {f : MvPowerSeries τ ℂ} (hf : constantCoeff f = 1) :
    constantCoeff (seriesLog f) = 0 :=
  PowerSeries.constantCoeff_subst_eq_zero (by simp [hf]) _ PowerSeries.constantCoeff_log

theorem pderiv_seriesLog {f : MvPowerSeries τ ℂ} (hf : constantCoeff f = 1) (i : τ) :
    f * pderiv i (seriesLog f) = pderiv i f := by
  have he : constantCoeff (f-1) = 0 := by simp [hf]
  have hs : PowerSeries.HasSubst (f-1) := PowerSeries.HasSubst.of_constantCoeff_zero he
  have e := congrArg (PowerSeries.subst (f-1)) (PowerSeries.derivative_log_mul_one_add_X (A:=ℂ))
  rw [PowerSeries.subst_mul hs,PowerSeries.subst_add hs,PowerSeries.subst_X hs] at e
  have hn : PowerSeries.subst (f-1) (1 : PowerSeries ℂ) = 1 := by
    rw [← PowerSeries.coe_substAlgHom hs, map_one]
  rw [hn,add_sub_cancel] at e
  rw [seriesLog,pderiv_subst_univariate _ he, map_sub, pderiv_one, sub_zero,
    ← mul_assoc,mul_comm f,e,one_mul]


theorem seriesLog_mul {f g : MvPowerSeries τ ℂ}
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    seriesLog (f*g) = seriesLog f + seriesLog g := by
  have h : constantCoeff (f*g) = 1 := by simp [hf,hg]
  apply pderiv.ext
  · intro i
    have hn : f*g ≠ 0 := by intro he;rw [he,map_zero] at h;exact zero_ne_one h
    apply mul_left_cancel₀ hn
    rw [pderiv_seriesLog h,Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,mul_add]
    calc
      _ = g * pderiv i f + f * pderiv i g := by ring
      _ = _ := by
        rw [← pderiv_seriesLog hf i,← pderiv_seriesLog hg i]
        ring
  · rw [constantCoeff_seriesLog h,map_add,constantCoeff_seriesLog hf,constantCoeff_seriesLog hg,add_zero]

theorem seriesLog_one : seriesLog (1 : MvPowerSeries τ ℂ) = 0 := by
  have h := seriesLog_mul (τ:=τ) (f:=1) (g:=1) (map_one _) (map_one _)
  rw [one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem log_prod_units {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries τ ℂ)
    (h : ∀ k ∈ s, constantCoeff (f k) = 1) :
    seriesLog (∏ k ∈ s, f k) = ∑ k ∈ s, seriesLog (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (seriesLog_one (τ:=τ))
  | @insert i s hi ih =>
    have hs : ∀ k ∈ s, constantCoeff (f k) = 1 := fun k hk => h k (Finset.mem_insert_of_mem hk)
    have he : constantCoeff (∏ k ∈ s, f k) = 1 := by
      rw [map_prod]; exact Finset.prod_eq_one hs
    rw [Finset.prod_insert hi,Finset.sum_insert hi,
      seriesLog_mul (h i (Finset.mem_insert_self _ _)) he, ih hs]

theorem seriesLog_toMv (k : τ) (f : PowerSeries ℂ) (hf : PowerSeries.constantCoeff f = 1) :
    seriesLog (f.toMvPowerSeries k) =
      PowerSeries.toMvPowerSeries k (PowerSeries.subst (f-1) (PowerSeries.log ℂ)) := by
  have ha : PowerSeries.HasSubst (f-1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hf])
  rw [seriesLog,← map_one (PowerSeries.toMvPowerSeries k), ← map_sub,
    PowerSeries.toMvPowerSeries_eq_subst,PowerSeries.toMvPowerSeries_eq_subst,
    PowerSeries.subst_comp_subst_apply ha (PowerSeries.HasSubst.X k)]

theorem log_prod_branches [Fintype τ] (f : τ → PowerSeries ℂ)
    (h : ∀ k, PowerSeries.constantCoeff (f k) = 1) :
    seriesLog (∏ k, (f k).toMvPowerSeries k) =
      ∑ k, PowerSeries.toMvPowerSeries k (PowerSeries.subst (f k-1) (PowerSeries.log ℂ)) := by
  rw [log_prod_units]
  · exact Finset.sum_congr rfl fun k _ => seriesLog_toMv k (f k) (h k)
  · intro k _
    rw [PowerSeries.toMvPowerSeries_eq_subst, PowerSeries.constantCoeff_subst_of_constantCoeff_zero
      (by simp)]
    simpa using h k

#print axioms log_prod_branches
end
end PiClose
