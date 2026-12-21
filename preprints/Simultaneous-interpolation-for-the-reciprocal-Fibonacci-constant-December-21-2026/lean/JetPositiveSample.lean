module

public import JetPositiveGate

@[expose] public section

open Finset Filter FibonacciSpacing FibonacciPrimary FibonacciSort

namespace FibFrame.Gates

open Thin

theorem sampleHeight_upper {n : ℕ} (i : Grid n) : sampleHeight i ≤ 2*(n:ℝ) := by
  have hi := i.isLt
  have hstop : sampleAt i ≤ gridStop n := by
    unfold sampleAt gridCount at *
    omega
  have hg : 0 ≤ (Numeric.g:ℝ) := by norm_num [Numeric.g,Numeric.r]
  have hg' : (Numeric.g:ℝ) ≤ 2 := by norm_num [Numeric.g,Numeric.r]
  have hfloor := Nat.floor_le (div_nonneg (mul_nonneg hg (Nat.cast_nonneg n)) (by norm_num : (0:ℝ) ≤ 2))
  change (gridStop n:ℝ) ≤ (Numeric.g:ℝ)*(n:ℝ)/2 at hfloor
  have hm := (Nat.cast_le.mpr hstop).trans hfloor
  unfold sampleHeight
  push_cast
  nlinarith only [hm,mul_le_mul_of_nonneg_right hg' (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]

theorem sample_inverse_norm {n : ℕ} (i : Grid n) :
    ‖(samplePoint (sampleAt i))⁻¹‖ = Real.exp (-jetPhiLog*sampleHeight i) := by
  rw [norm_inv,samplePoint_norm,← Real.exp_neg,neg_mul]
  rfl

theorem sample_inverse_small {R : ℝ} (hR : 1 ≤ R) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Grid n, R*‖(samplePoint (sampleAt i))⁻¹‖ ≤ 1/2 := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hκ := jetPhiLog_pos
  obtain ⟨N,hN⟩ := exists_nat_gt (2*Real.log (2*R)/jetPhiLog)
  filter_upwards [eventually_ge_atTop N] with n hn i
  have hN' : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hn' := (div_lt_iff₀ hκ).mp (hN.trans_le hN')
  have hf : (1/2:ℝ) ≤ Numeric.f := by norm_num [Numeric.f,Numeric.l]
  have hm := (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg n : 0 ≤ (n:ℝ))).trans (sampleHeight_lower i)
  have hlog : Real.log (2*R) ≤ jetPhiLog*sampleHeight i := by
    nlinarith only [hn',mul_le_mul_of_nonneg_left hm hκ.le]
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  rw [mul_assoc,mul_comm ‖(samplePoint (sampleAt i))⁻¹‖ (2:ℝ),← mul_assoc,mul_comm R 2,
    sample_inverse_norm,← Real.exp_log (by positivity : 0 < 2*R),← Real.exp_add]
  exact Real.exp_le_one_iff.mpr (by linarith)

theorem sampleGoal_proof : sampleGoal := by
  intro ε hε
  have hε' : 0 < ε/2 := div_pos hε (by norm_num)
  have hκ := jetPhiLog_pos
  obtain ⟨R,hR,hcoef⟩ := positiveSeries_geometric
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  let D := 2*Real.log R+1+2*jetPhiLog
  have hD : 2 ≤ D+1 := by
    have h := Real.log_nonneg hR
    dsimp [D]
    linarith
  filter_upwards [sample_scalar_decomposition (ε/2) hε',sample_inverse_small hR,
    eventually_ge_atTop (1:ℕ), eventually_linear_absorb (A := D+1) (mul_pos hκ hε')] with n hscalar hy hn hsmall u v huv i
  obtain ⟨Q,E,hQ,hQB,hEB⟩ := hscalar u v huv i
  let y := (samplePoint (sampleAt i))⁻¹
  let m := sampleHeight i
  let J := jetLength n
  let W := targetScale/(Numeric.ν:ℝ)
  let A := Real.exp (jetPhiLog*((W+ε/2)*(n:ℝ)^2+(Numeric.H:ℝ)*m^2-targetScale*(n:ℝ)^2))
  let B := Real.exp (jetPhiLog*((W+ε/2)*(n:ℝ)^2-(Numeric.E:ℝ)*m^2))
  let c (t : ℕ) := Q.1*y^t+E*y^t
  let P (b : Bool) := if b then qPiece J y Q else ePiece J y E
  have hx : ‖y‖ = Real.exp (-jetPhiLog*m) := sample_inverse_norm i
  have hyl : R*‖y‖ ≤ 1/2 := hy i
  have hm2 := sampleHeight_upper i
  have hm0 : 0 ≤ m := by dsimp [m,sampleHeight]; positivity
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hJn : (J:ℝ) ≤ n := by exact_mod_cast jetLength_le n
  have hJ := (jetLength_bound n).2
  refine ⟨c,P,?_,?_⟩
  · intro r l _
    rw [flatSample,hQ r]
    change y^l*(component r Q+E*(if r then positiveJetValue y else 1)) = _
    rw [mul_add,Fintype.sum_bool,show P false = ePiece J y E by rfl,show P true = qPiece J y Q by rfl]
    have he := ePiece_split J y E r l
    have hq := qPiece_split J y Q r l
    rw [show y^l*(E*(if r then positiveJetValue y else 1)) =
      E*y^l*(if r then positiveJetValue y else 1) by ring,he,hq]
    change _ = freeRow J (fun t => Q.1*y^t+E*y^t) r l + _
    rw [freeRow_add]
    ring
  · intro r l _ b a ha
    cases b
    · change ‖(ePiece J y E).term J false a r l‖ ≤ _
      refine (ePiece_norm hR hcoef hyl r l a ha).trans ?_
      have hRpow : R^(2*J) ≤ Real.exp (2*Real.log R*n) := by
        refine (pow_le_pow_right₀ hR (Nat.mul_le_mul_left 2 (jetLength_le n))).trans_eq ?_
        calc
          _ = (Real.exp (Real.log R))^(2*n) := by rw [Real.exp_log hR0]
          _ = _ := by rw [← Real.exp_natCast_mul,Nat.cast_mul]; congr 1; push_cast; ring
      have htwo : (2:ℝ) ≤ Real.exp n := by linarith only [Real.add_one_le_exp (n:ℝ), hn1]
      have he : ‖E‖ ≤ B := hEB
      rw [hx,← Real.exp_natCast_mul]
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul htwo he (norm_nonneg _) (Real.exp_pos _).le)
          hRpow (by positivity) (by positivity)) (Real.exp_pos _).le).trans ?_
      dsimp [B]
      simp only [mul_assoc,← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hjerr : (Numeric.j:ℝ)*(n:ℝ)-(J:ℝ) ≤ 1 := by linarith
      have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hjerr hm0) hκ.le
      have hh' := mul_le_mul_of_nonneg_left hm2 hκ.le
      dsimp [D] at hsmall
      change _ ≤ jetPhiLog*(ε*(n:ℝ)^2+(W*(n:ℝ)^2+
        (-(Numeric.E:ℝ)*m^2-(Numeric.j:ℝ)*(n:ℝ)*m-(a:ℝ)*m)))
      push_cast
      nlinarith only [hh,hh',hsmall,(Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
    · change ‖(qPiece J y Q).term J true a r l‖ ≤ _
      have hq₁ : ‖Q.1‖ ≤ A := hQB false
      have hq₂ : ‖Q.2‖ ≤ A := hQB true
      refine (qPiece_norm hR hcoef (hyl.trans (by norm_num)) hq₁ hq₂ r l a ha).trans ?_
      have hpoly : (J:ℝ)+2 ≤ Real.exp (2*(n:ℝ)) := by
        linarith only [hJn,hn1,Real.add_one_le_exp (2*(n:ℝ))]
      rw [hx,← Real.exp_natCast_mul]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le)
        (Real.exp_pos _).le).trans ?_
      simp only [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hD' := mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
      change _ ≤ jetPhiLog*(ε*(n:ℝ)^2+(W*(n:ℝ)^2+
        ((Numeric.H:ℝ)*m^2-targetScale*(n:ℝ)^2-(a:ℝ)*m)))
      nlinarith only [hD',hsmall]

end FibFrame.Gates
