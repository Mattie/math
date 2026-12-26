import AssemblyPNTPrimeNumeratorPNT
import AssemblyScales

/-! The sharp clearing coefficient uses the prime number theorem for ψ. -/
namespace PiClose
open Real Filter Finset
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

theorem lcm_rate : Tendsto (fun n : ℕ => log (Nat.lcmUpto n) / n) atTop (𝓝 1) := by
  apply WeakPNT'.congr
  intro n
  rw [← Chebyshev.psi_eq_log_lcmUpto,Chebyshev.psi,Nat.floor_natCast]
  have he : Ioc 0 n = (Iic n).erase 0 := by ext i; simp;omega
  rw [he,← Finset.sum_erase_add (Iic n) (fun i => vonMangoldt i)
    (show 0 ∈ Iic n by simp)]
  simp

theorem lcm_eventually {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → log (Nat.lcmUpto n) ≤ (1+η)*n := by
  apply eventually_atTop.mp
  filter_upwards [lcm_rate.eventually_lt_const (show 1 < 1+η by linarith),
    eventually_gt_atTop (0:ℕ)] with n h hn
  exact (div_lt_iff₀ (by positivity : (0:ℝ) < n)).mp h |>.le

namespace Run
variable {a d D : ℝ} (r : Run a d D)
def X (i : Fin r.m) : ℝ := (r.W.xCast i : ℝ)
def v (i : Fin r.m) : ℝ := (r.W.u i:ℝ) * r.X i
def cut (i : Fin r.m) : ℕ := ⌈r.v i / r.k⌉₊ - 1
def L (η : ℝ) := (1+η) * r.maxU / r.k

theorem X_le (i : Fin r.m) : r.M^2 ≤ r.X i := by
  unfold X MixedWeights.xCast
  rw [Rat.cast_natCast]
  exact r.x.high i

theorem u_le (i : Fin r.m) : (r.W.u i : ℝ) ≤ r.maxU := by
  have hu : (0:ℝ) < r.W.u i := by exact_mod_cast r.W.u_pos i
  rw [maxU,← log_le_iff_le_exp hu]
  exact (r.W.log_le i).trans (div_le_div_of_nonneg_right (r.x.bounded i).2.2.2 r.t_nonneg)

theorem v_ge (i : Fin r.m) : r.M^2 ≤ r.v i := by
  have h := r.X_le i
  exact h.trans (le_mul_of_one_le_left ((sq_nonneg _).trans h) (by exact_mod_cast r.W.one_le_u i))

theorem cut_large (hd : 0 < d) (N : ℕ) :
    ∀ᶠ r in large a d D, ∀ i, N ≤ r.cut i := by
  filter_upwards [k_div.eventually_lt_const (show (0:ℝ) < 1 by norm_num),
    (k_top hd).eventually (eventually_gt_atTop 0), M_top.eventually
      (eventually_ge_atTop ((N:ℝ)+1)),m_pos] with r h hr hu hm i
  have hk := (div_lt_one (r.M_pos hm)).mp h
  have hh : (N:ℝ)+1 ≤ (⌈r.v i/r.k⌉₊:ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    rw [le_div_iff₀ hr]
    apply le_trans _ (r.v_ge i)
    rw [sq]
    exact mul_le_mul hu hk.le hr.le r.M_nonneg
  have h' : N+1 ≤ ⌈r.v i/r.k⌉₊ := by exact_mod_cast hh
  exact Nat.le_sub_one_of_lt h'

theorem clearing (hd : 0 < d) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r in large a d D, ∀ i, log (Nat.lcmUpto (r.cut i)) ≤ r.L η * r.X i := by
  obtain ⟨N,hN⟩ := lcm_eventually hη
  filter_upwards [cut_large hd (N+1),(k_top hd).eventually (eventually_gt_atTop 0)]
    with r h hk i
  have hi := h i
  have hb : N+1 ≤ ⌈r.v i/r.k⌉₊ - 1 := hi
  have hv : 0 ≤ r.v i := (sq_nonneg _).trans (r.v_ge i)
  have hx : 0 ≤ r.X i := (sq_nonneg _).trans (r.X_le i)
  have he : (r.cut i:ℝ) ≤ r.v i / r.k := by
    unfold cut
    rw [Nat.cast_sub (by omega : 1 ≤ ⌈r.v i/r.k⌉₊), Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (div_nonneg hv hk.le)]
  calc
    _ ≤ (1+η)*r.cut i := hN _ ((Nat.le_succ _).trans hi)
    _ ≤ (1+η)*(r.v i/r.k) := by gcongr
    _ ≤ (1+η)*(r.maxU*r.X i/r.k) := by unfold v;gcongr;exact r.u_le i
    _ = _ := by unfold L; ring
end Run

#print axioms lcm_rate
#print axioms Run.clearing
end
end PiClose
