module

public import PrimaryRows

@[expose] public section

noncomputable section
namespace FibonacciMassCross
open Finset Filter Topology FibonacciPrimary MeasureScout.Density

def sumPrefixes (A : ℕ → ℝ) (N : ℕ) := ∑ k ∈ range N, A k

theorem sum_sq (N : ℕ) :
    (∑ k ∈ range N, (k:ℝ)^2) = (N:ℝ)*((N:ℝ)-1)*(2*(N:ℝ)-1)/6 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring

theorem sum_prefix_errors_vanish {A : ℕ → ℝ} {c : ℝ} (hA : asymp A c) :
    Tendsto (fun n : ℕ => (∑ k ∈ range n, (A k-c*(k:ℝ)^2))/(n:ℝ)^3) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K,hK,hErr⟩ := global_error hA (show 0 < ε/2 by positivity)
  have hLim := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).pow 2).const_mul K
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero] at hLim
  filter_upwards [hLim.eventually (gt_mem_nhds (show 0 < ε/2 by positivity)),eventually_gt_atTop (0:ℕ)]
    with n hn hn0
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hs : |∑ k ∈ range n, (A k-c*(k:ℝ)^2)| ≤ (ε/2)*(n:ℝ)^3+K*(n:ℝ) := by
    calc
      _ ≤ ∑ k ∈ range n, |A k-c*(k:ℝ)^2| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ range n, ((ε/2)*(n:ℝ)^2+K) := by
        apply sum_le_sum
        intro k hk
        have hk' : (k:ℝ) ≤ (n:ℝ) := by exact_mod_cast (mem_range.mp hk).le
        exact (hErr k).trans (add_le_add_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hk' 2)
          (by positivity : 0 ≤ ε/2)) K)
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (pow_pos hn' _)]
  apply (div_lt_iff₀ (pow_pos hn' 3)).mpr
  change K*(1/(n:ℝ))^2 < ε/2 at hn
  have hE := mul_lt_mul_of_pos_right hn (pow_pos hn' 3)
  have he : K*(1/(n:ℝ))^2*(n:ℝ)^3 = K*(n:ℝ) := by field_simp
  rw [he] at hE
  linarith

theorem sum_prefix_lim {A : ℕ → ℝ} {c : ℝ} (hA : asymp A c) :
    Tendsto (fun n : ℕ => sumPrefixes A n/(n:ℝ)^3) atTop (𝓝 (c/3)) := by
  have h := sum_prefix_errors_vanish hA
  have hδ := tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)
  have hP : Tendsto (fun n : ℕ => c*(∑ k ∈ range n, (k:ℝ)^2)/(n:ℝ)^3)
      atTop (𝓝 (c/3)) := by
    have hh := (((tendsto_const_nhds (x:=(1:ℝ))).sub hδ).mul
      ((tendsto_const_nhds (x:=(2:ℝ))).sub hδ)).const_mul (c/6)
    simp only [sub_zero,one_mul,show (c/6)*2=c/3 by ring] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [sum_sq]
    field_simp
  have hsum := h.add hP
  rw [zero_add] at hsum
  refine hsum.congr' (Eventually.of_forall fun n => ?_)
  unfold sumPrefixes
  rw [sum_sub_distrib,←mul_sum,←add_div,sub_add_cancel]

theorem ramp_discrete (F : ℕ → ℝ) (N : ℕ) :
    (∑ d ∈ Ioc 0 N, F d*((N:ℝ)-(d:ℝ))) =
      sumPrefixes (fun k => ∑ d ∈ Ioc 0 k,F d) N := by
  induction N with
  | zero => simp [sumPrefixes]
  | succ N ih =>
    rw [sumPrefixes,sum_range_succ,← sumPrefixes,← ih,sum_Ioc_succ_top (Nat.zero_le N)]
    rw [show F (N+1)*(((N+1:ℕ):ℝ)-((N+1:ℕ):ℝ))=0 by ring,add_zero]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun d _ => by push_cast; ring

def rankPrefix := primaryPrefix (fun _ => True)

theorem prefix_asymp : asymp rankPrefix MeasureScout.Density.c := primary_all_asymp

theorem primaryAtom_nonneg (d : ℕ) : 0 ≤ primaryAtom d := by
  unfold primaryAtom
  exact sum_nonneg fun q _ => weight_nonneg d q

theorem prefix_eq (N : ℕ) : rankPrefix N = ∑ d ∈ Ioc 0 N,primaryAtom d := by
  simp [rankPrefix,primaryPrefix]

theorem ramp_prefix_lim :
    Tendsto (fun N : ℕ => (∑ d ∈ Ioc 0 N,primaryAtom d*((N:ℝ)-(d:ℝ)))/(N:ℝ)^3)
      atTop (𝓝 (MeasureScout.Density.c/3)) := by
  simpa only [ramp_discrete,← prefix_eq] using sum_prefix_lim prefix_asymp

end FibonacciMassCross
