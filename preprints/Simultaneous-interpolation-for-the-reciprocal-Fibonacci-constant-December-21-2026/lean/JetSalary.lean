module

public import JetSalaryAlgebra

@[expose] public section

open Filter MeasureScout FibonacciSpacing FibonacciPrimary
open scoped goldenRatio

namespace FibFrame.Gates

open Packed

theorem sample_test_size {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (u v : ℤ), goodTest n u v →
      (v:ℝ) ≤ Real.exp (jetPhiLog*((targetScale/(Numeric.ν:ℝ)+ε)*(n:ℝ)^2)) := by
  let W := targetScale/(Numeric.ν:ℝ)
  have hW : 0 < W := div_pos target_pos (zero_lt_two.trans large_exp)
  obtain ⟨N,hN⟩ := exists_nat_gt (3*W/ε)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (1:ℕ)] with n hn hn₁ u v huv
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn₁
  have hnN : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hp := (div_lt_iff₀ hε).mp (hN.trans_le hnN)
  have h₁ := mul_le_mul_of_nonneg_right hp.le (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
  have h₂ := mul_le_mul_of_nonneg_left hn1 hW.le
  have h : W*((n:ℝ)+1)^2 ≤ (W+ε)*(n:ℝ)^2 := by nlinarith only [h₁,h₂]
  simpa only [jetPhiLog, W] using
    (test_size huv).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h logφ_pos.le))

theorem sample_scalar_decomposition :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ (u v:ℤ), goodTest n u v → ∀ i : Grid n,
      ∃ (Q : ℂ × ℂ) (E : ℂ),
        (∀ r : Bool, plusComplex (component r (testZ (sampleAt i) u v)) =
          component r Q + E*(if r then positiveJetValue (samplePoint (sampleAt i))⁻¹ else 1)) ∧
        (∀ r : Bool, ‖component r Q‖ ≤ Real.exp (jetPhiLog*
          ((targetScale/(Numeric.ν:ℝ)+ε)*(n:ℝ)^2+(Numeric.H:ℝ)*(sampleHeight i)^2-targetScale*(n:ℝ)^2))) ∧
        ‖E‖ ≤ Real.exp (jetPhiLog*((targetScale/(Numeric.ν:ℝ)+ε)*(n:ℝ)^2-
          (Numeric.E:ℝ)*(sampleHeight i)^2)) := by
  intro ε hε
  obtain ⟨M,hM⟩ := eventually_atTop.mp sample_frame_cost
  obtain ⟨J,hJ⟩ := eventually_atTop.mp positiveJet_at_sample
  filter_upwards [sampleAt_eventually_ge (max 2 J), sampleAt_even_eventually M,
    sample_test_size hε] with n hnJ hnM hnV u v huv i
  let l := sampleAt i
  let m := 2*l
  let a := (multiplier m:ℝ)
  let η := (u:ℝ)-(v:ℝ)*xi
  let Qr (r : Bool) := a*η*sampleFrameQ l r
  let Er := a*(v:ℝ)*(Packed.E l).1
  let Q : ℂ × ℂ := ((Qr false:ℂ),(Qr true:ℂ))
  let E : ℂ := (Er:ℂ)
  have h2l : 2 ≤ l := (le_max_left ..).trans (hnJ i)
  have hJl : J ≤ l := (le_max_right ..).trans (hnJ i)
  have hml : m/2 = l := by dsimp [m]; omega
  have ha : 0 ≤ a := by positivity
  have hv : 0 < (v:ℝ) := by exact_mod_cast huv.1
  have hvBound := hnV u v huv
  have hη : |η| ≤ Real.exp (jetPhiLog*((targetScale/(Numeric.ν:ℝ)+ε)*(n:ℝ)^2-targetScale*(n:ℝ)^2)) := by
    have he : η = -(v:ℝ)*(xi-(u:ℝ)/(v:ℝ)) := by dsimp [η]; field_simp; ring
    have herr := test_error huv
    rw [he,abs_mul,abs_neg,abs_of_nonneg hv.le,xi_series]
    refine (mul_le_mul hvBound herr (abs_nonneg _) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    dsimp [jetPhiLog]
    congr 1
    ring
  have hPow : ∀ r : Bool, a*|sampleFrameQ l r| ≤ phiExp ((Numeric.H:ℝ)*(m:ℝ)^2) := by
    intro r
    let j : ℕ := if r then 1 else 0
    have hj : j ≤ 1 := by cases r <;> decide
    have hdvd : 2 ∣ m := ⟨l,rfl⟩
    have H := (hM m (hnM i) hdvd j hj).1
    simpa only [hml,m,a,j,sampleFrameQ] using H
  have hErr : a*|(Packed.E l).1| ≤ phiExp (-(Numeric.E:ℝ)*(m:ℝ)^2) := by
    have hdvd : 2 ∣ m := ⟨l,rfl⟩
    have H := (hM m (hnM i) hdvd 0 zero_le_one).2
    simpa only [hml,m,a,Packed.E,add_zero] using H
  have hQr (r : Bool) : component r Q = (Qr r:ℂ) := by cases r <;> rfl
  have hnorm (x : ℝ) : ‖(x:ℂ)‖ = |x| := Complex.norm_real _
  refine ⟨Q,E,fun r => ?_,fun r => ?_,?_⟩
  · rw [testZ_real_decomposition,hQr]
    dsimp [Er,Qr,E,a,η,l,m]
    push_cast
    have he := sampled_error_direction h2l (hJ l hJl) r
    dsimp only [l] at he
    rw [he]
    ring
  · rw [hQr,hnorm]
    dsimp [Qr]
    rw [abs_mul,abs_mul,abs_of_nonneg ha, mul_right_comm a]
    refine (mul_le_mul (hPow r) hη (abs_nonneg _) (phiExp_pos _).le).trans_eq ?_
    unfold phiExp
    rw [← Real.exp_add]
    change _ = Real.exp (jetPhiLog*((targetScale/(Numeric.ν:ℝ)+ε)*(n:ℝ)^2+
      (Numeric.H:ℝ)*(m:ℝ)^2-targetScale*(n:ℝ)^2))
    dsimp [jetPhiLog]
    congr 1
    ring
  · change ‖(Er:ℂ)‖ ≤ _
    rw [hnorm]
    dsimp [Er]
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hv.le,mul_right_comm a]
    refine (mul_le_mul hErr hvBound hv.le (phiExp_pos _).le).trans_eq ?_
    unfold phiExp
    rw [← Real.exp_add]
    change _ = Real.exp (jetPhiLog*((targetScale/(Numeric.ν:ℝ)+ε)*(n:ℝ)^2-(Numeric.E:ℝ)*(m:ℝ)^2))
    dsimp [jetPhiLog]
    congr 1
    ring

end FibFrame.Gates
