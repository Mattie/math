import AssemblyLimits

/-! Express all of the second order costs in units of 1/m. -/
namespace PiClose.Run
open PiMixedExponents Real Filter Finset
open scoped Topology
noncomputable section
variable {a d D : ℝ} (r : Run a d D)

def G (η : ℝ) := 1 - 1/r.M + η/r.M
def P := 2/r.M
def δ := 1/r.M^2
def share := 1-r.δ
def maxDegree := 2 * (log (8*r.K*r.R) + r.maxU) / r.M^2

/-- A small allowance is used both in Proposition 17 and in the prime number theorem. -/
def budget (η : ℝ) : ℝ :=
  η-1 + (1+η)*r.maxU*(1+2/r.k) + (r.A^2+r.B^2-2*r.N)*(r.M/(r.M+2)) +
    2/r.M + log 2/r.k*(r.M/(r.M+2)) +
    2*(log (8*r.K*r.R)/r.M + r.maxU/r.M) + r.B/r.M

theorem budget_lim (η : ℝ) (ha : 0 < a) (ha' : a < 1/2) (hd : 0 < d) :
    Tendsto (fun r => r.budget η) (large a d D) (𝓝 (2*η)) := by
  have hu : Tendsto maxU (large a d D) (𝓝 1) := maxU_lim
  have hb : Tendsto B (large a d D) (𝓝 1) := B_lim ha hd
  have ht := (hu.const_mul (1+η)).mul (((k_top hd).const_div_atTop 2).const_add 1)
  have hc := ((((A_lim ha ha' hd).pow 2).add (hb.pow 2)).sub (N_lim.const_mul 2)).mul M_ratio
  have hw := ((k_top (a:=a) (D:=D) hd).const_div_atTop (log 2)).mul M_ratio
  have hm := ((log_KR_div_M ha hd).add (hu.div_atTop M_top)).const_mul 2
  have h := (((((ht.const_add (η-1)).add hc).add
    (M_top.const_div_atTop 2)).add hw).add hm).add (hb.div_atTop M_top)
  convert h using 2 <;> first | rfl | ring

theorem Wbar_nonneg : 0 ≤ r.Wbar := by
  have h := r.M_nonneg
  unfold Wbar mean
  positivity

theorem Wbar_floor (hm : 0 < r.m) : 1 - (r.S+2)/r.M ≤ r.Wbar := by
  have h := r.M_pos hm
  have hs : 0 ≤ r.S := r.W.S_nonneg
  have hu : 1 - r.S/r.M ≤ mean (fun i => exp (-log (r.W.u i))) := by
    have he := sum_le_sum (s := univ)
      (fun i => fun _ => add_one_le_exp (-log (r.W.u i:ℝ)))
    rw [sum_add_distrib,sum_neg_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_one] at he
    change -r.S + r.M ≤ _ at he
    unfold mean
    change (1 - r.S/r.M) ≤ _ / r.M
    rw [le_div_iff₀ h,sub_mul,one_mul,div_mul_cancel₀ _ h.ne']
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (show 0 ≤ r.M/(r.M+2) by positivity))
  field_simp
  linarith

theorem clearing_cost (hm : 0 < r.m) (hk : 0 < r.k) {η : ℝ} (hη : 0 < η) (he : η ≤ 1) :
    r.M * ((1+η) * r.maxU/r.k * (r.G η - r.Wbar)) ≤ (1+η)*r.maxU*(1+2/r.k) := by
  have h := r.M_pos hm
  have hu : 0 < r.maxU := exp_pos _
  have h1 : r.M * (r.G η - r.Wbar) ≤ r.k + 2 := by
    have h2 := mul_le_mul_of_nonneg_left (r.Wbar_floor hm) h.le
    unfold G
    have h3 : r.S ≤ r.k := r.W.κ_ge
    field_simp at h2 ⊢
    linarith
  calc
    _ = (1+η)*r.maxU/r.k * (r.M * (r.G η-r.Wbar)) := by ring
    _ ≤ (1+η)*r.maxU/r.k * (r.k+2) := by gcongr
    _ = _ := by field_simp

#print axioms budget_lim
#print axioms clearing_cost
end
end PiClose.Run
