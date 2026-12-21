module

public import StarPriceScalar

@[expose] public section

open Finset Filter Thin

namespace FibFrame.Gates

theorem starProduct_growth (w : ℕ → ℂ) (hb : StarInitial w) (ht : StarTransfer w)
    {M : ℝ} (hM : 1 ≤ M)
    (hs : ∀ j : ℕ, ‖starScalar w j‖ ≤ M*Real.exp (-100*jetPhiLog*(2*(j:ℝ)+1))) :
    ∃ B ≥ 0, ∀ j k : ℕ, k ≤ 16 →
      ‖((starProduct j).act (1,(k:ℂ))).1‖ ≤ B*M^j*Real.exp (-100*jetPhiLog*(j:ℝ)^2) := by
  let f (k : ℕ) := ‖((starProduct 0).act (1,(k:ℂ))).1‖
  let B := ∑ k ∈ range 17, f k
  have hB : 0 ≤ B := sum_nonneg (fun k _ => norm_nonneg _)
  refine ⟨B,hB,?_⟩
  intro j k hk
  induction j with
  | zero =>
    simp only [pow_zero, Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,Real.exp_zero,mul_one]
    exact single_le_sum (f := f) (fun _ _ => norm_nonneg _) (mem_range.mpr (by omega))
  | succ j ih =>
    rw [starProduct_first_step w hb ht,norm_mul]
    refine (mul_le_mul ih (hs j) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [show B*M^j*Real.exp (-100*jetPhiLog*(j:ℝ)^2)*(M*Real.exp (-100*jetPhiLog*(2*(j:ℝ)+1))) =
      B*(M^j*M)*(Real.exp (-100*jetPhiLog*(j:ℝ)^2)*Real.exp (-100*jetPhiLog*(2*(j:ℝ)+1))) by ring]
    rw [← pow_succ,← Real.exp_add]
    congr 2
    push_cast
    ring

theorem starColumnBound_of_transport (w : ℕ → ℂ) (hb : StarInitial w)
    (ht : StarTransfer w) (hw : StarGerm w) : StarColumnBound := by
  obtain ⟨M,hM,hm⟩ := star_scalar_bound w ht hw
  obtain ⟨B,hB,hbnd⟩ := starProduct_growth w hb ht hM hm
  obtain ⟨N,hN⟩ := eventually_atTop.mp (star_germ_bounded w hw)
  have hκ := jetPhiLog_pos
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hlog := Real.log_nonneg hM
  let C := 50*jetPhiLog+Real.log M/2
  refine ⟨2*(N:ℝ)+1,2*B,C,by positivity,by positivity,by positivity,?_⟩
  intro n i hi hrad r
  let j := i.1.val.2/4
  let s := radial i
  let v : ℂ × ℂ := (1,(pick i.1.val.1 i.1.val.2:ℂ))
  have hjS : s = 2*(j:ℝ)+1 := starRadius i hi
  have hj : N ≤ j := by
    exact_mod_cast (show (N:ℝ) ≤ j by linarith only [hrad,hjS])
  have he : adjustedGate false i.1.val i.2 = ((starProduct j).act v).1 • (1,w j) :=
    (starColumn_product i hi).trans (starProduct_line w hb ht v j)
  have hnorm : ‖((starProduct j).act v).1‖ ≤ B*Real.exp (-100*jetPhiLog*s^2/4+C*s) := by
    refine (hbnd j (pick i.1.val.1 i.1.val.2) (pick_le ..)).trans ?_
    rw [show M^j = Real.exp (Real.log M*(j:ℝ)) by rw [mul_comm,Real.exp_natCast_mul,Real.exp_log hM0],
      mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
    have hj1 : (j:ℝ) ≤ s/2 := by linarith only [hjS]
    have hlog' := mul_le_mul_of_nonneg_left hj1 hlog
    dsimp [C]
    rw [hjS]
    nlinarith only [hlog,hκ]
  rw [he]
  cases r
  · simp only [component,Bool.false_eq_true,ite_false,Prod.smul_fst,smul_eq_mul,mul_one]
    exact hnorm.trans (mul_le_mul_of_nonneg_right (by linarith : B ≤ 2*B) (Real.exp_pos _).le)
  · simp only [component,ite_true,Prod.smul_snd,smul_eq_mul,norm_mul]
    exact (mul_le_mul hnorm (hN j hj) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem starAlignment_of_transport (w : ℕ → ℂ) (hb : StarInitial w)
    (ht : StarTransfer w) (hw : StarGerm w) : StarAlignment := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hw
  refine ⟨2*(N:ℝ)+1,by positivity,?_⟩
  intro n i hi hr
  let j := i.1.val.2/4
  let v : ℂ × ℂ := (1,(pick i.1.val.1 i.1.val.2:ℂ))
  have hjS : radial i = 2*(j:ℝ)+1 := starRadius i hi
  have hj : N ≤ j := by
    exact_mod_cast (show (N:ℝ) ≤ j by linarith only [hr,hjS])
  have he : adjustedGate false i.1.val i.2 = ((starProduct j).act v).1 • (1,w j) :=
    (starColumn_product i hi).trans (starProduct_line w hb ht v j)
  have hy : (coordPoint i)⁻¹ = starGateY j := by rw [hi.2,starPoint_arg,starGateY]
  rw [he,hy,← hN j hj]
  simp only [Prod.smul_snd,Prod.smul_fst,smul_eq_mul,one_mul,mul_comm]

end FibFrame.Gates
