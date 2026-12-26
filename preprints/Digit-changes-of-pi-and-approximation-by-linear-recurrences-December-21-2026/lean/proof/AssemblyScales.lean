import WeightsBasic
import AssemblyExpand

/-! The filter of all tuples and all their allowed rational weight choices. -/
namespace PiClose
open PiMixedExponents Real Filter Finset
open scoped Topology
noncomputable section

structure Run (a d D : ℝ) where
  m : ℕ
  x : MixedTuple m a d D
  W : MixedWeights x

namespace Run
variable {a d D : ℝ}
def large (a d D : ℝ) : Filter (Run a d D) := comap Run.m atTop

variable (r : Run a d D)
def M : ℝ := r.m
def t : ℝ := √r.M
def S : ℝ := r.W.S
def k : ℝ := r.W.κ
def K : ℝ := r.W.K
def w : ℝ := r.W.w₀
def R : ℝ := r.w / r.M
def C : ℝ := log (r.R / (16*r.K))
def cRatio : ℝ := r.C / r.k
def maxU : ℝ := exp (D / r.t)
def eK : ℝ := log r.K - a*r.S
def shift (i : Fin r.m) : ℝ := r.M * (r.x.s i / r.t - log (r.W.u i))
def drift : ℝ := mean r.shift
def basis : ℝ := mean r.x.s * r.t
def logB : ℝ := -log r.K / r.M
def logA : ℝ := mean r.x.l / r.t + (log r.K - r.S + log r.cRatio) / r.M
def A : ℝ := exp r.logA
def B : ℝ := exp r.logB
def bShift : ℝ := a*r.basis - log r.K
def aShift : ℝ := r.drift - r.bShift + log r.cRatio
def N : ℝ := mean fun i => exp (r.x.l i / r.t - log (r.W.u i))
def Wbar : ℝ := r.M / (r.M+2) * mean (fun i => exp (-log (r.W.u i)))
def Nbar : ℝ := r.M / (r.M+2) * r.N

theorem M_top : Tendsto M (large a d D) atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_comap
theorem t_top : Tendsto t (large a d D) atTop :=
  tendsto_sqrt_atTop.comp M_top
theorem m_pos : ∀ᶠ r in large a d D, 0 < r.m :=
  tendsto_comap.eventually (eventually_gt_atTop 0)
theorem M_nonneg : 0 ≤ r.M := Nat.cast_nonneg _
theorem t_nonneg : 0 ≤ r.t := sqrt_nonneg _
theorem M_pos (hm : 0 < r.m) : 0 < r.M := Nat.cast_pos.mpr hm
theorem t_pos (hm : 0 < r.m) : 0 < r.t := sqrt_pos.2 (r.M_pos hm)
theorem t_sq : r.t^2 = r.M := sq_sqrt r.M_nonneg

theorem S_top (hd : 0 < d) : Tendsto S (large a d D) atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  have ht : Tendsto (fun r : Run a d D => d*r.t) (large a d D) atTop :=
    t_top.const_mul_atTop hd
  filter_upwards [m_pos, ht.eventually (eventually_ge_atTop (b+1))] with r hm hh
  have h1 : 1 ≤ (r.m:ℝ) := by exact_mod_cast hm
  have h2 : ((r.m:ℝ)^3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h1)
  exact le_trans (by linarith : b ≤ d*r.t - ((r.m:ℝ)^3)⁻¹) (r.W.S_bounds hm).1

theorem k_top (hd : 0 < d) : Tendsto k (large a d D) atTop :=
  tendsto_atTop_mono (fun r => r.W.κ_ge) (S_top hd)

theorem sqrt_div : Tendsto (fun r : Run a d D => r.t/r.M) (large a d D) (𝓝 0) := by
  apply (t_top.const_div_atTop 1).congr'
  filter_upwards [m_pos] with r hm
  have hp := r.t_pos hm
  rw [← r.t_sq]
  field_simp

theorem k_div : Tendsto (fun r : Run a d D => r.k/r.M) (large a d D) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun r => D*(r.t/r.M) + 1/r.M) (large a d D) (𝓝 0) by
      simpa using (sqrt_div.const_mul D).add (M_top.const_div_atTop 1)) ?_ ?_
  · exact Eventually.of_forall fun r => div_nonneg (Nat.cast_nonneg _) r.M_nonneg
  filter_upwards [m_pos] with r hm
  rw [← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right
    (r.W.κ_lt.le.trans (add_le_add_left (r.W.S_bounds hm).2 _)) r.M_nonneg

theorem log_k_div (hd : 0 < d) :
    Tendsto (fun r : Run a d D => log r.k / r.k) (large a d D) (𝓝 0) :=
  isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (k_top hd)

theorem log_M_div_k (hd : 0 < d) :
    Tendsto (fun r : Run a d D => log r.M / r.k) (large a d D) (𝓝 0) := by
  have small : Tendsto (fun r : Run a d D => log r.M/r.t) (large a d D) (𝓝 0) := by
    simpa only [t, sqrt_eq_rpow, Function.comp_def] using
      (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).tendsto_div_nhds_zero.comp
        (M_top (a:=a) (d:=d) (D:=D))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun r => (log r.M/r.t) * (2/d)) (large a d D) (𝓝 0) by
      simpa using small.mul_const (2/d)) ?_ ?_
  · exact Eventually.of_forall fun r => div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _)
  filter_upwards [m_pos,(k_top hd).eventually (eventually_ge_atTop 1)] with r hm h
  have p := r.t_pos hm
  have q : 0 < r.k := by linarith
  have h1 : 1 ≤ (r.m:ℝ) := by exact_mod_cast hm
  have h2 : ((r.m:ℝ)^3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h1)
  have h3 : d*r.t - ((r.m:ℝ)^3)⁻¹ ≤ r.k := (r.W.S_bounds hm).1.trans r.W.κ_ge
  have h4 : d*r.t ≤ 2*r.k := by linarith
  have h5 : 0 ≤ log r.M := log_natCast_nonneg _
  field_simp
  nlinarith

#print axioms log_M_div_k
end Run
end
end PiClose
