module

public import JetDenominator
public import JetCutoff

@[expose] public section

open Polynomial
open scoped PowerSeries

namespace Thin

variable {K : Type*} [NormedField K]

def jetPoint (q x : K) (i : ℕ) : K := q^i*x

theorem jetPoint_succ (q x : K) (i : ℕ) : jetPoint q x (i+1) = q*jetPoint q x i := by
  rw [jetPoint, jetPoint, pow_succ', mul_assoc]

theorem jetPoint_radius {q x : K} {κ s : ℝ}
    (hq : ‖q‖ = Real.exp (2*κ)) (hx : ‖x‖ ≤ Real.exp (-κ*s)) (i : ℕ) :
    ‖jetPoint q x i‖ ≤ Real.exp (-κ*(s-2*i)) := by
  rw [jetPoint, norm_mul, norm_pow, hq]
  calc
    _ ≤ Real.exp (2*κ)^i*Real.exp (-κ*s) := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = _ := by rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring

noncomputable def jetAt (w : K⟦X⟧) (D : ℕ) (s : ℝ) (q x : K) (i : ℕ) : K :=
  (w.trunc (jetCut D s i)).eval (jetPoint q x i)

/-- Factor-by-factor estimates on the prefix where the log radius is
above S. The constants in the three numerical assumptions at S are
fixed before the start radius s varies. -/
theorem jetTransfer_factor_bounds
    {q x : K} {a b c d : K[X]} (w : K⟦X⟧)
    {κ R G s S M P : ℝ} {D L Ldet : ℕ}
    (hκ : 0 < κ) (hR : 0 ≤ R) (hG : 1 ≤ G) (hM : 0 ≤ M) (hP : 0 ≤ P) (hD : 0 < D)
    (hS : 2 ≤ S) (hs : S ≤ s)
    (hq : ‖q‖ = Real.exp (2*κ)) (hx : ‖x‖ ≤ Real.exp (-κ*s))
    (hrG : R ≤ G) (hrqG : R*‖q‖ ≤ G)
    (hsmall : G*Real.exp (-(κ*S)/2) ≤ 1)
    (hden : ((L : ℝ)+1)*M*((D : ℝ)/κ+2)*Real.exp (-(κ*S)/2) ≤ ‖d.coeff 0‖/2)
    (hcut : 4*(κ*D+(((D : ℝ)*Real.log G+κ)/2+3*D)) ≤ (κ*D)*S)
    (hdet : X^D ∣ a*d-b*c) (hb0 : b.coeff 0 = 0) (hd0 : d.coeff 0 ≠ 0)
    (ha : a.natDegree ≤ L) (hb : b.natDegree ≤ L) (hc : c.natDegree ≤ L) (hd : d.natDegree ≤ L)
    (hDegDet : (a*d-b*c).natDegree ≤ Ldet)
    (hA : ∀ i, ‖a.coeff i‖ ≤ M) (hB : ∀ i, ‖b.coeff i‖ ≤ M)
    (hC : ∀ i, ‖c.coeff i‖ ≤ M) (hD' : ∀ i, ‖d.coeff i‖ ≤ M)
    (hCoefDet : ∀ i, ‖(a*d-b*c).coeff i‖ ≤ P)
    (hcoef : ∀ i, ‖PowerSeries.coeff i w‖ ≤ R^i*jetQuadraticWeight (Real.exp κ) D i)
    (hw : (c : K⟦X⟧)+(d : K⟦X⟧)*w -
      ((a : K⟦X⟧)+(b : K⟦X⟧)*w)*PowerSeries.rescale q w = 0)
    (i : ℕ) (hi : i < jetStop s S) :
    let t := s-2*i
    let y := jetPoint q x i
    let p := jetAt w D s q x i
    let p' := jetAt w D s q x (i+1)
    let C₀ := ((D : ℝ)*Real.log G+κ)/2+3*D
    (0 ≤ t ∧ 4*(κ*D+C₀) ≤ (κ*D)*t) ∧
      (‖a.eval y‖ ≤ ((L : ℝ)+1)*M ∧ ‖b.eval y‖ ≤ ((L : ℝ)+1)*M ∧
       ‖c.eval y‖ ≤ ((L : ℝ)+1)*M ∧ ‖d.eval y‖ ≤ ((L : ℝ)+1)*M) ∧
      ‖a.eval y*d.eval y-b.eval y*c.eval y‖ ≤ ((Ldet : ℝ)+1)*P*Real.exp (-(κ*D)*t) ∧
      ‖d.coeff 0‖/2 ≤ ‖d.eval y-b.eval y*p'‖ ∧
      ‖c.eval y+d.eval y*p-(a.eval y+b.eval y*p)*p'‖ ≤
        (M*Real.exp (3*((L : ℝ)+2))) * Real.exp (-(κ*D)*t^2/4+C₀*t) := by
  let t := s-2*(i : ℝ)
  let y := jetPoint q x i
  let k := jetCut D s i
  let j := jetCut D s (i+1)
  let C₀ := ((D : ℝ)*Real.log G+κ)/2+3*D
  have ht : S ≤ t := jetStop_prefix hs hi.le
  have ht0 : 0 ≤ t := (by linarith : 0 ≤ S).trans ht
  have ht2 : 2 ≤ t := hS.trans ht
  have hy := jetPoint_radius hq hx i
  have hy1 : ‖y‖ ≤ 1 := hy.trans (Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hκ.le ht0]))
  have hsmall' : G*Real.exp (-(κ*t)/2) ≤ 1 := by
    have h : -(κ*t)/2 ≤ -(κ*S)/2 := by
      have := mul_le_mul_of_nonneg_left ht hκ.le
      linarith
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (zero_le_one.trans hG)).trans hsmall
  have hden' : ((L : ℝ)+1)*M*((D : ℝ)/κ+2)*Real.exp (-(κ*t)/2) ≤ ‖d.coeff 0‖/2 := by
    have h : -(κ*t)/2 ≤ -(κ*S)/2 := by
      have := mul_le_mul_of_nonneg_left ht hκ.le
      linarith
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (by positivity)).trans hden
  obtain ⟨hk₀, hk₁⟩ := jetCut_bounds D (i := i) ht0
  obtain ⟨hDk, hjk, hkj⟩ := jetCut_step D (i := i) ht2
  have hj₁ : (j : ℝ) ≤ (D : ℝ)*t/2 := ((by exact_mod_cast hjk : (j : ℝ) ≤ k)).trans hk₁
  have hArg : jetPoint q x (i+1) = q*y := jetPoint_succ q x i
  have norm_poly (p : K[X]) (hp : p.natDegree ≤ L) (hco : ∀ i, ‖p.coeff i‖ ≤ M) :
      ‖p.eval y‖ ≤ ((L : ℝ)+1)*M := by
    simpa only [pow_zero, mul_one] using jet_polynomial_eval_order hM hy1 hp hco
      (k := 0) (by simp)
  have hdetEval : ‖a.eval y*d.eval y-b.eval y*c.eval y‖ ≤
      ((Ldet : ℝ)+1)*P*Real.exp (-(κ*D)*t) := by
    rw [← eval_mul, ← eval_mul, ← eval_sub]
    have h := jet_polynomial_eval_order hP hy1 hDegDet hCoefDet hdet
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (pow_le_pow_left₀ (norm_nonneg y) hy _).trans_eq ?_
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  refine ⟨⟨ht0, hcut.trans (mul_le_mul_of_nonneg_left ht (by positivity))⟩,
    ⟨norm_poly a ha hA, norm_poly b hb hB, norm_poly c hc hC, norm_poly d hd hD'⟩,
    hdetEval, ?_, ?_⟩
  · simpa only [jetAt, j, hArg, y] using
      jet_denominator_lower q w hκ hR hG ht0 hM hrqG hy hsmall' hD hj₁ hb0 hb hd hB hD' hcoef hden'
  · have h := truncated_transfer_residual_exp q w hκ.le hR hG ht0 hM hrG hrqG hy hsmall'
      hD hDk hjk hkj hk₀ hk₁ hdet hb0 hd0 ha hb hc hd hA hB hC hD' hcoef hw
    simpa only [twoJetResidual, eval_sub, eval_add, eval_mul, eval_comp, eval_C, eval_X,
      jetAt, hArg, y, C₀] using h

end Thin
