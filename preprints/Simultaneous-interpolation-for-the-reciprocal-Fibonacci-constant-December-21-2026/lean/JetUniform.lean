module

public import JetPrefix
public import JetThreshold

@[expose] public section

open Polynomial
open scoped PowerSeries

namespace Thin

variable {K : Type*} [NormedField K]

/-- Uniform directional decay for the polynomial-coordinate transfer
on the prefix ending in a fixed annulus. All constants are chosen
before the starting log radius varies. -/
theorem jet_transfer_uniform
    (reverse : Bool) (ι : ℝ →+* K) (hι : ∀ r : ℝ, ‖ι r‖ = |r|)
    {q : K} {a b c d : K[X]} (w : K⟦X⟧)
    {κ R M P : ℝ} {D L Ldet : ℕ}
    (hκ : 0 < κ) (hR : 0 ≤ R) (hM : 0 ≤ M) (hP : 0 ≤ P) (hD : 0 < D)
    (hq : ‖q‖ = Real.exp (2*κ))
    (hdet : X^D ∣ a*d-b*c) (hb0 : b.coeff 0 = 0) (hd0 : d.coeff 0 ≠ 0)
    (ha : a.natDegree ≤ L) (hb : b.natDegree ≤ L) (hc : c.natDegree ≤ L) (hd : d.natDegree ≤ L)
    (hDegDet : (a*d-b*c).natDegree ≤ Ldet)
    (hA : ∀ i, ‖a.coeff i‖ ≤ M) (hB : ∀ i, ‖b.coeff i‖ ≤ M)
    (hC : ∀ i, ‖c.coeff i‖ ≤ M) (hD' : ∀ i, ‖d.coeff i‖ ≤ M)
    (hCoefDet : ∀ i, ‖(a*d-b*c).coeff i‖ ≤ P)
    (hcoef : ∀ i, ‖PowerSeries.coeff i w‖ ≤ R^i*jetQuadraticWeight (Real.exp κ) D i)
    (hw : (c : K⟦X⟧)+(d : K⟦X⟧)*w -
      ((a : K⟦X⟧)+(b : K⟦X⟧)*w)*PowerSeries.rescale q w = 0) :
    ∃ S B C : ℝ, 2 ≤ S ∧ 0 ≤ B ∧ 0 ≤ C ∧ ∀ s ≥ S, ∀ x : K,
      ‖x‖ ≤ Real.exp (-κ*s) →
      let n := jetStop s S
      let v (p : K[X]) (i : ℕ) := p.eval (jetPoint q x i)
      ‖jetIterate (fun i => jetDirectionalAction reverse (v a i) (v b i) (v c i) (v d i))
        0 n (jetDirection reverse (jetAt w D s q x 0))‖ ≤
          B*Real.exp (-(κ*D)*s^2/4+C*s) := by
  let G := max 1 (max R (R*‖q‖))
  have hG : 1 ≤ G := le_max_left _ _
  have hrG : R ≤ G := (le_max_left ..).trans (le_max_right ..)
  have hrqG : R*‖q‖ ≤ G := (le_max_right ..).trans (le_max_right ..)
  let A₀ := κ*D
  let B₀ := M*Real.exp (3*((L : ℝ)+2))
  let C₀ := ((D : ℝ)*Real.log G+κ)/2+3*D
  let K₀ := ((L : ℝ)+1)*M
  let P₀ := ((Ldet : ℝ)+1)*P
  let δ := ‖d.coeff 0‖/2
  have hδ : 0 < δ := div_pos (norm_pos_iff.mpr hd0) (by norm_num)
  have hA₀ : 0 < A₀ := by
    dsimp [A₀]
    exact mul_pos hκ (by exact_mod_cast hD)
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; have := Real.log_nonneg hG; positivity
  let M' := max 1 (max (2*K₀) ((P₀+K₀*B₀)/δ))
  have hM' : 1 ≤ M' := le_max_left .. 
  have hM'K : 2*K₀ ≤ M' := (le_max_left ..).trans (le_max_right ..)
  have hM'P : (P₀+K₀*B₀)/δ ≤ M' := (le_max_right ..).trans (le_max_right ..)
  let Q := K₀*((D : ℝ)/κ+2)
  have hQ : 0 ≤ Q := by dsimp [Q,K₀]; positivity
  obtain ⟨S, hS, hsmall, hden, hcut⟩ := jet_choose_threshold (C := C₀)
    hκ hA₀ hG hQ hδ
  let B₁ := Real.exp (A₀*(S+2)^2/4)*((D : ℝ)*(S+2)/2+1)
  have hB₁ : 0 ≤ B₁ := by
    dsimp [B₁]
    have : 0 ≤ S+2 := by linarith
    positivity
  let C₁ := Real.log (2*M')/2
  have hC₁ : 0 ≤ C₁ := div_nonneg (Real.log_nonneg (by linarith)) (by norm_num)
  refine ⟨S,B₁+B₀,C₁+C₀,hS,add_nonneg hB₁ hB₀,add_nonneg hC₁ hC₀,fun s hs x hx => ?_⟩
  let n := jetStop s S
  let t := s-2*(n : ℝ)
  let p := jetAt w D s q x
  have hs0 : 0 ≤ s := by linarith
  obtain ⟨hST, htUpper⟩ := jetStop_bounds hs
  change S ≤ t at hST
  change t < S+2 at htUpper
  have ht0 : 0 ≤ t := by linarith
  have htExp : Real.exp (-(κ*t)/2) ≤ Real.exp (-(κ*S)/2) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hST hκ.le
    linarith
  have hsmallT : G*Real.exp (-(κ*t)/2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left htExp (zero_le_one.trans hG)).trans hsmall
  have hk := (jetCut_bounds D (i := n) ht0).2
  have hp := jet_trunc_eval_bound w (x := jetPoint q x n) hκ.le hR hG hrG
    (jetPoint_radius hq hx n) hsmallT hD hk hcoef
  have hp' : ‖p n‖ ≤ (D : ℝ)*(S+2)/2+1 := by
    change ‖(w.trunc (jetCut D s n)).eval (jetPoint q x n)‖ ≤ _
    have hkt : (jetCut D s n : ℝ) ≤ (D : ℝ)*t/2 := hk
    have hdt := mul_le_mul_of_nonneg_left htUpper.le (Nat.cast_nonneg D : 0 ≤ (D : ℝ))
    linarith only [hp, hkt, hdt]
  have hU : ‖jetDirection reverse (p n)‖ ≤ (D : ℝ)*(S+2)/2+1 := by
    have hh : 1 ≤ (D : ℝ)*(S+2)/2+1 := by
      have ht : 0 ≤ S+2 := by linarith
      have hh := mul_nonneg (Nat.cast_nonneg D : 0 ≤ (D : ℝ)) ht
      linarith
    cases reverse
    · change max ‖(1 : K)‖ ‖-p n‖ ≤ _
      simpa only [norm_one, norm_neg] using max_le hh hp'
    · change max ‖-p n‖ ‖(1 : K)‖ ≤ _
      simpa only [norm_one, norm_neg] using max_le hp' hh
  have hTerm : Real.exp (A₀*t^2/4)*‖jetDirection reverse (p n)‖ ≤ B₁ := by
    apply mul_le_mul _ hU (norm_nonneg _) (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    have htSq := pow_le_pow_left₀ ht0 htUpper.le 2
    have := mul_le_mul_of_nonneg_left htSq hA₀.le
    linarith
  have hExp : 1 ≤ Real.exp (C₀*s) := Real.one_le_exp (mul_nonneg hC₀ hs0)
  have hMax : max (Real.exp (A₀*t^2/4)*‖jetDirection reverse (p n)‖)
      (B₀*Real.exp (C₀*s)) ≤ (B₁+B₀)*Real.exp (C₀*s) := by
    apply max_le
    · exact hTerm.trans (le_mul_of_one_le_right hB₁ hExp |>.trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB₀) (Real.exp_pos _).le))
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB₁) (Real.exp_pos _).le
  have hMpow : (2*M')^n ≤ Real.exp (C₁*s) := by
    have hn : (n:ℝ) ≤ s/2 := by
      dsimp [t] at hST
      linarith
    rw [← Real.exp_log (by linarith : 0 < 2*M'), ← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hn (Real.log_nonneg (by linarith : 1 ≤ 2*M'))
    dsimp [C₁]
    linarith
  have h := jet_transfer_prefix_bound reverse ι hι w hκ hR hG hM hP hD hS hs hq hx
    hrG hrqG hsmall hden hcut hdet hb0 hd0 ha hb hc hd hDegDet hA hB hC hD' hCoefDet hcoef hw
    hM' (by dsimp [K₀] at hM'K; linarith) hM'P
  refine h.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul hMpow hMax (by positivity) (Real.exp_pos _).le) (Real.exp_pos _).le).trans_eq ?_)
  rw [mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

end Thin
