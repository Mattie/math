module

public import JetPolyNorm

@[expose] public section

open Polynomial
open scoped PowerSeries

namespace Thin

variable {K : Type*} [NormedField K]

theorem scaledCoeff_twoJetResidual (q : K) {a b c d p p' : K[X]} {r M : ℝ}
    (hr : 0 ≤ r) (_hM : 0 ≤ M)
    (ha : ∀ i, scaledCoeff r a i ≤ M) (hb : ∀ i, scaledCoeff r b i ≤ M)
    (hc : ∀ i, scaledCoeff r c i ≤ M) (hd : ∀ i, scaledCoeff r d i ≤ M)
    (hp : ∀ i, scaledCoeff r p i ≤ 1)
    (hp' : ∀ i, scaledCoeff r (p'.comp (C q*X)) i ≤ 1) (n : ℕ) :
    scaledCoeff r (twoJetResidual q a b c d p p') n ≤ M*(n+2)^2 := by
  let z := p'.comp (C q*X)
  have hd' : scaledCoeff r (d*p) n ≤ (n+1)*M := by
    simpa only [mul_one] using scaledCoeff_mul_le hr zero_le_one d p n (fun i _ => hd i) (fun i _ => hp i)
  have ha' : scaledCoeff r (a*z) n ≤ (n+1)*M := by
    simpa only [mul_one] using scaledCoeff_mul_le hr zero_le_one a z n (fun i _ => ha i) (fun i _ => hp' i)
  have hpz (i : ℕ) (hi : i ≤ n) : scaledCoeff r (p*z) i ≤ (n : ℝ)+1 := by
    have h := scaledCoeff_mul_le hr zero_le_one p z i (fun j _ => hp j) (fun j _ => hp' j)
    simp only [mul_one] at h
    have hle : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi
    linarith only [h, hle]
  have hb' : scaledCoeff r (b*(p*z)) n ≤ (n+1)*M*(n+1) :=
    scaledCoeff_mul_le hr (by positivity) b (p*z) n (fun i _ => hb i) hpz
  change scaledCoeff r (c+d*p-(a+b*p)*z) n ≤ _
  rw [add_mul, mul_assoc]
  have h₁ := scaledCoeff_sub_le hr (c+d*p) (a*z+b*(p*z)) n
  have h₂ := scaledCoeff_add_le hr c (d*p) n
  have h₃ := scaledCoeff_add_le hr (a*z) (b*(p*z)) n
  nlinarith only [h₁, h₂, h₃, hc n, hd', ha', hb']

theorem twoJetResidual_degree_le (q : K) {a b c d p p' : K[X]} {M k : ℕ}
    (ha : a.natDegree ≤ M) (hb : b.natDegree ≤ M) (hc : c.natDegree ≤ M) (hd : d.natDegree ≤ M)
    (hp : p.natDegree ≤ k) (hp' : p'.natDegree ≤ k) :
    (twoJetResidual q a b c d p p').natDegree ≤ M+2*k := by
  have hdp : (d*p).natDegree ≤ M+k := (natDegree_mul_le ..).trans (Nat.add_le_add hd hp)
  have hbp : (b*p).natDegree ≤ M+k := (natDegree_mul_le ..).trans (Nat.add_le_add hb hp)
  have hleft : (c+d*p).natDegree ≤ M+k :=
    (natDegree_add_le ..).trans (max_le (hc.trans (Nat.le_add_right ..)) hdp)
  have ha' : (a+b*p).natDegree ≤ M+k :=
    (natDegree_add_le ..).trans (max_le (ha.trans (Nat.le_add_right ..)) hbp)
  have hk' := (natDegree_scaled_argument_le p' q).trans hp'
  have hright : ((a+b*p)*p'.comp (C q*X)).natDegree ≤ (M+k)+k :=
    (natDegree_mul_le ..).trans (Nat.add_le_add ha' hk')
  have hbound : (M+k)+k = M+2*k := by omega
  unfold twoJetResidual
  rw [← hbound, ← max_self ((M+k)+k)]
  exact natDegree_sub_le_of_le (hleft.trans (Nat.le_add_right ..)) hright

/-- Finite least-term residual bound on a small circle. The polynomial
transfer is fixed, the two truncation lengths are allowed to differ by
its determinant order, and the radius inequality absorbs the quadratic
coefficient weight. -/
theorem truncated_transfer_residual (q : K) {a b c d : K[X]} (w : K⟦X⟧)
    {x : K} {φ R r s M : ℝ} {D j k L : ℕ}
    (hφ : 1 ≤ φ) (hR : 0 ≤ R) (hr : 0 < r) (hx : ‖x‖ ≤ r) (hM : 0 ≤ M)
    (hD : 0 < D) (hDj : D ≤ k) (hjk : j ≤ k) (hcount : k ≤ D+j)
    (hk : (k : ℝ) ≤ (D : ℝ)*s/2)
    (hradius : R*φ^(s/2)*r ≤ 1) (hradius' : R*φ^(s/2)*(‖q‖*r) ≤ 1)
    (hdet : X^D ∣ a*d-b*c) (hb0 : b.coeff 0 = 0) (hd0 : d.coeff 0 ≠ 0)
    (ha : a.natDegree ≤ L) (hb : b.natDegree ≤ L) (hc : c.natDegree ≤ L) (hd : d.natDegree ≤ L)
    (hA : ∀ i, scaledCoeff r a i ≤ M) (hB : ∀ i, scaledCoeff r b i ≤ M)
    (hC : ∀ i, scaledCoeff r c i ≤ M) (hD' : ∀ i, scaledCoeff r d i ≤ M)
    (hcoef : ∀ i, ‖PowerSeries.coeff i w‖ ≤ R^i*jetQuadraticWeight φ D i)
    (hw : (c : K⟦X⟧) + (d : K⟦X⟧)*w -
      ((a : K⟦X⟧) + (b : K⟦X⟧)*w)*PowerSeries.rescale q w = 0) :
    ‖(twoJetResidual q a b c d (w.trunc k) (w.trunc j)).eval x‖ ≤
      ((L : ℝ)+2*k+1) * (M*((L : ℝ)+2*k+2)^2) * (‖x‖/r)^k := by
  let p := w.trunc k
  let p' := w.trunc j
  let res := twoJetResidual q a b c d p p'
  have hp (i : ℕ) : scaledCoeff r p i ≤ 1 :=
    scaledCoeff_trunc_quad hφ hR hr.le hD hk hradius hcoef i
  have hp' (i : ℕ) : scaledCoeff r (p'.comp (C q*X)) i ≤ 1 := by
    rw [scaledCoeff_scaled_argument]
    exact scaledCoeff_trunc_quad hφ hR (mul_nonneg (norm_nonneg _) hr.le) hD
      ((by exact_mod_cast hjk : (j : ℝ) ≤ (k : ℝ)).trans hk) hradius' hcoef i
  have hpL : p.natDegree ≤ k := by
    apply natDegree_le_iff_degree_le.mpr
    exact le_of_lt (PowerSeries.degree_trunc_lt w k)
  have hpL' : p'.natDegree ≤ k := by
    apply le_trans (b := j) _ hjk
    apply natDegree_le_iff_degree_le.mpr
    exact le_of_lt (PowerSeries.degree_trunc_lt w j)
  have hresL : res.natDegree ≤ L+2*k := twoJetResidual_degree_le q ha hb hc hd hpL hpL'
  have hz : X^k ∣ res := shorter_projective_jet q w hDj hjk hcount hdet hb0 hd0 hw
  let B := M*((L : ℝ)+2*k+2)^2
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hcoeff (i : ℕ) (hi : i ≤ res.natDegree) : scaledCoeff r res i ≤ B := by
    have h := scaledCoeff_twoJetResidual q hr.le hM hA hB hC hD' hp hp' i
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hM)
    apply pow_le_pow_left₀ (by positivity)
    have hiR : (i : ℝ) ≤ ((L+2*k : ℕ) : ℝ) := by exact_mod_cast hi.trans hresL
    push_cast at hiR
    linarith
  have hres := polynomial_eval_tail hr hx hB0 hcoeff hz
  refine hres.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (div_nonneg (norm_nonneg _) hr.le) _))
  apply mul_le_mul_of_nonneg_right _ hB0
  have hrr : (res.natDegree : ℝ) ≤ ((L+2*k : ℕ) : ℝ) := by exact_mod_cast hresL
  push_cast at hrr
  linarith

end Thin
