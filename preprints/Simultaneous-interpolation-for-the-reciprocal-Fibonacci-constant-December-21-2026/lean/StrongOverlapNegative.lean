module

public import StrongOverlapHoles
public import JetNegativeEntries

@[expose] public section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Finset Filter
open scoped PowerSeries goldenRatio

namespace FibFrame.Gates
open Packed Thin

theorem strongHighGain_le_fee {n j t : ℕ} (hjt : j ≤ t) :
    strongHighGain n n j ≤ fee n t := by
  unfold strongHighGain fee
  exact sum_le_sum fun _ _ => max_le_max le_rfl (sub_le_sub_right (Nat.cast_le.mpr hjt) _)

theorem strong_divergent_level_bound {n t j : ℕ} (hjt : j ≤ t)
    (ht : (t:ℝ)-j ≤ (389/2:ℝ)*n) :
    ((t:ℝ)-j)^2/389 ≤ fee n t+tax n j-strongHighGain n n j := by
  have h := overlap_ramp_quadratic (by norm_num : 0 < (389/2:ℝ)) n ((t:ℝ)-j)
    (sub_nonneg.mpr (Nat.cast_le.mpr hjt)) ht
  norm_num at h
  refine h.trans ?_
  unfold fee tax strongHighGain
  rw [← sum_add_distrib, ← sum_sub_distrib]
  exact sum_le_sum fun y _ => strong_level_ramp_le n y (Nat.cast_le.mpr hjt)
theorem strong_divergent_taylor_entries :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (right : Bool) (j t : ℕ), t < jetLength n →
      ‖divergentEntry t right j‖ ≤ Real.exp (C*n+jetPhiLog*
        (fee n t+(if right then tax n j else 0)-strongHighGain n n j)) := by
  obtain ⟨C,hC,h⟩ := negative_coefficient_quadratic
  have hκ := jetPhiLog_pos
  refine ⟨C,hC,fun n right j t ht => ?_⟩
  have ht' : (t:ℝ) ≤ n := by exact_mod_cast ht.le.trans (jetLength_le n)
  cases right
  · by_cases he : t = j
    · subst t
      simp only [divergentEntry,Bool.false_eq_true,ite_false,ite_true,norm_one,add_zero]
      apply Real.one_le_exp
      have hh := strongHighGain_le_fee (n := n) (t := j) le_rfl
      exact add_nonneg (by positivity) (mul_nonneg hκ.le (sub_nonneg.mpr hh))
    · simp only [divergentEntry,Bool.false_eq_true,ite_false,ite_eq_right he,norm_zero]
      positivity
  · by_cases hjt : j ≤ t
    · simp only [divergentEntry,ite_true,ite_eq_left hjt]
      refine (h (t-j)).trans (Real.exp_le_exp.mpr ?_)
      have hjt' : (j:ℝ) ≤ t := by exact_mod_cast hjt
      have hh := strong_divergent_level_bound hjt (by nlinarith only [ht',(Nat.cast_nonneg j : 0 ≤ (j:ℝ)),(Nat.cast_nonneg n : 0 ≤ (n:ℝ))] :
        (t:ℝ)-j ≤ (389/2:ℝ)*n)
      rw [Nat.cast_sub hjt]
      have H := mul_le_mul_of_nonneg_left hh hκ.le
      have H' := mul_le_mul_of_nonneg_left (show (t:ℝ)-j ≤ n by linarith only [ht',(Nat.cast_nonneg j : 0 ≤ (j:ℝ))]) hC
      nlinarith only [H,H']
    · simp only [divergentEntry,ite_true,ite_eq_right hjt,norm_zero]
      positivity

theorem strong_divergent_root_entries :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ 100, ∀ (right : Bool) (j : ℕ), ∀ i ∈ band n false,
      ∀ t ≤ negCap n (radialFloor i),
        ‖(if t = negCap n (radialFloor i) then divergentResidual i right j
          else (coordPoint i)^t*(divergentGate i).1*divergentEntry t right j)‖ ≤
          Real.exp (C*n+jetPhiLog*(289*(radial i)^2/4+
            (if right then tax n j else 0)-loss n (radialFloor i) t-
            strongHighGain n (radialFloor i) j)) := by
  obtain ⟨B,C₁,hB,hC₁,hG⟩ := divergent_gate_uniform
  obtain ⟨C₂,hC₂,hcoeff⟩ := negative_coefficient_quadratic
  obtain ⟨C₃,hC₃,hres⟩ := divergent_right_residual_cost
  have hκ := jetPhiLog_pos
  let C := B+C₁+120*C₂+C₃+jetPhiLog
  have hC : 0 ≤ C := by positivity
  refine ⟨C,hC,fun n hn right j i hi t ht => ?_⟩
  let s := radial i
  let v := radialFloor i
  let cap := negCap n v
  let x := coordPoint i
  let u := divergentGate i
  let A := 289*s^2/4
  let T := if right then tax n j else 0
  let E := C*n+jetPhiLog*(A+T-loss n v t-strongHighGain n v j)
  have hT : 0 ≤ T := by
    dsimp [T]
    split_ifs
    · unfold tax
      exact sum_nonneg fun _ _ => le_max_left ..
    · exact le_rfl
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast ((by decide : 1 ≤ 100).trans hn)
  have hsn : s ≤ (n:ℝ) := radial_le_n i
  have hv : (v:ℝ) ≤ s := (radialFloor_mem i).1
  have hvn : v ≤ n := radialFloor_le i
  have ht' : (t:ℝ) ≤ 120*(n:ℝ) := by exact_mod_cast ht.trans (negCap_linear_bound hn i hi)
  have hx : ‖x‖ = Real.exp (-jetPhiLog*s) := negative_coord_norm i (mem_filter.mp hi).2
  have hGN := hG n i hi
  have hnorm {w : ℂ} (hw : ‖w‖ ≤ B*Real.exp (289*jetPhiLog*s^2/4+C₁*s)) (p : ℕ) :
      ‖x^p*w‖ ≤ Real.exp ((B+C₁)*n+jetPhiLog*(A-(v:ℝ)*p)) := by
    rw [norm_mul,norm_pow,hx,← Real.exp_natCast_mul]
    refine (mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le).trans ?_
    calc
      _ = B*(Real.exp ((p:ℝ)*(-jetPhiLog*s))*Real.exp (289*jetPhiLog*s^2/4+C₁*s)) := by ring
      _ = B*Real.exp ((p:ℝ)*(-jetPhiLog*s)+(289*jetPhiLog*s^2/4+C₁*s)) := by rw [← Real.exp_add]
      _ ≤ Real.exp B*Real.exp ((p:ℝ)*(-jetPhiLog*s)+(289*jetPhiLog*s^2/4+C₁*s)) :=
        mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp B] : B ≤ Real.exp B) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1 := mul_le_mul_of_nonneg_left hn1 hB
        have h2 := mul_le_mul_of_nonneg_left hsn hC₁
        have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hκ.le) (Nat.cast_nonneg p)
        dsimp [A]
        nlinarith only [h1,h2,h3]
  have hplain {w : ℂ} (hw : ‖w‖ ≤ B*Real.exp (289*jetPhiLog*s^2/4+C₁*s))
      (hjt : t ≤ j) :
      ‖x^j*w‖ ≤ Real.exp E := by
    refine (hnorm hw j).trans (Real.exp_le_exp.mpr ?_)
    have hh := strong_loss_highGain_le n v t j hjt
    have h := mul_le_mul_of_nonneg_left (show B+C₁ ≤ C by dsimp [C]; linarith) (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
    have hT' := mul_nonneg hκ.le hT
    have hf := mul_le_mul_of_nonneg_left hh hκ.le
    dsimp [E]
    nlinarith only [h,hT',hf]
  have htcap : t ≤ cap := ht
  have hfee := fee_sub_depth n v t hvn htcap
  have htax : strongHighGain n v j ≤ strongHighGain n n j := by
    unfold strongHighGain
    exact sum_le_sum_of_subset_of_nonneg (range_mono hvn) (fun _ _ _ => le_max_left ..)
  change ‖(if t = cap then divergentResidual i right j else x^t*u.1*divergentEntry t right j)‖ ≤ Real.exp E
  by_cases htcap' : t = cap
  · rw [ite_eq_left htcap']
    by_cases hjcap : j < cap
    · cases right
      · rw [divergentResidual_left, ite_eq_left hjcap, norm_zero]
        positivity
      · have hcost := hres n hn i hi j hjcap
        have hjt : j ≤ t := htcap' ▸ hjcap.le
        have hquad := strong_divergent_level_bound hjt (show (t:ℝ)-j ≤ (389/2:ℝ)*n by
          nlinarith only [ht', (Nat.cast_nonneg j : 0 ≤ (j:ℝ)), (Nat.cast_nonneg n : 0 ≤ (n:ℝ))])
        rw [ite_eq_left htcap'] at hfee
        have hh : ((t:ℝ)-j)^2/389-(v:ℝ)*t ≤ T-loss n v t-strongHighGain n v j+n := by
          dsimp [T]
          linarith only [hfee,hquad,htax]
        refine hcost.trans (Real.exp_le_exp.mpr ?_)
        change C₃*(n:ℝ)+jetPhiLog*(A+((cap:ℝ)-j)^2/389-(v:ℝ)*cap) ≤ E
        rw [← htcap']
        have h := mul_le_mul_of_nonneg_left hh hκ.le
        have h' := mul_le_mul_of_nonneg_right (show C₃+jetPhiLog ≤ C by dsimp [C]; nlinarith only [hB,hC₁,hC₂])
          (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
        dsimp [E]
        nlinarith only [h,h']
    · have hjcap' : cap ≤ j := Nat.le_of_not_gt hjcap
      have hjt : t ≤ j := htcap'.trans_le hjcap'
      cases right
      · rw [divergentResidual_left, ite_eq_right hjcap]
        exact hplain hGN.1 hjt
      · rw [divergentResidual_right, show negCap n (radialFloor i)-j = 0 from Nat.sub_eq_zero_of_le hjcap']
        simp only [PowerSeries.trunc_zero',Polynomial.eval_zero, mul_zero, sub_zero]
        exact hplain hGN.2.1 hjt
  · rw [ite_eq_right htcap']
    rw [ite_eq_right htcap'] at hfee
    cases right
    · by_cases he : t = j
      · subst t
        simp only [divergentEntry,Bool.false_eq_true,ite_false,ite_true,mul_one]
        exact hplain hGN.1 le_rfl
      · simp only [divergentEntry,Bool.false_eq_true,ite_false,ite_eq_right he,mul_zero,norm_zero]
        positivity
    · by_cases hjt : j ≤ t
      · simp only [divergentEntry,ite_true,ite_eq_left hjt]
        rw [norm_mul]
        have hc := hcoeff (t-j)
        rw [Nat.cast_sub hjt] at hc
        refine (mul_le_mul (hnorm hGN.1 t) hc (norm_nonneg _) (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hquad := strong_divergent_level_bound hjt (show (t:ℝ)-j ≤ (389/2:ℝ)*n by
          nlinarith only [ht', (Nat.cast_nonneg j : 0 ≤ (j:ℝ)), (Nat.cast_nonneg n : 0 ≤ (n:ℝ))])
        have hh : ((t:ℝ)-j)^2/389-(v:ℝ)*t ≤ T-loss n v t-strongHighGain n v j := by
          dsimp [T]
          linarith only [hfee,hquad,htax]
        have h := mul_le_mul_of_nonneg_left hh hκ.le
        have htj : (t:ℝ)-j ≤ 120*n := by linarith only [ht', (Nat.cast_nonneg j : 0 ≤ (j:ℝ))]
        have h' := mul_le_mul_of_nonneg_left htj hC₂
        have h'' := mul_le_mul_of_nonneg_right (show B+C₁+120*C₂ ≤ C by dsimp [C]; linarith)
          (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
        dsimp [E]
        nlinarith only [h,h',h'']
      · simp only [divergentEntry,ite_true,ite_eq_right hjt,mul_zero,norm_zero]
        positivity

theorem strong_divergent_single_entries :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ (right : Bool) (j : ℕ), j ≤ n →
      (∀ t < jetLength n, ‖divergentEntry t right j‖ ≤ Real.exp (C*n+jetPhiLog*
        (fee n t+(if right then tax n j else 0)-strongHighGain n n j))) ∧
      (∀ i ∈ band n false, ∀ t ≤ negCap n (radialFloor i),
        ‖(if t = negCap n (radialFloor i) then divergentResidual i right j
          else (coordPoint i)^t*(divergentGate i).1*divergentEntry t right j)‖ ≤
          Real.exp (C*n+jetPhiLog*(289*(radial i)^2/4+(if right then tax n j else 0)-
            loss n (radialFloor i) t-strongHighGain n (radialFloor i) j))) := by
  obtain ⟨A,hA,h₁⟩ := strong_divergent_taylor_entries
  obtain ⟨B,hB,h₂⟩ := strong_divergent_root_entries
  refine ⟨max A B,hA.trans (le_max_left ..),?_⟩
  filter_upwards [eventually_ge_atTop (100:ℕ)] with n hn
  intro right j _
  constructor
  · intro t ht
    exact (h₁ n right j t ht).trans (Real.exp_le_exp.mpr
      (add_le_add_left (mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg n)) _))
  · intro i hi t ht
    exact (h₂ n hn right j i hi t ht).trans (Real.exp_le_exp.mpr
      (add_le_add_left (mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg n)) _))

end FibFrame.Gates
