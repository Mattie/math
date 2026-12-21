module

public import JetProductDirection
public import JetFactorBounds

@[expose] public section

open Polynomial
open scoped PowerSeries

namespace Thin

variable {K : Type*} [NormedField K]

def jetDirectionalAction (reverse : Bool) (a b c d : K) : (K × K) →ₗ[K] (K × K) :=
  if reverse then jetMatrixAction d (-b) (-c) a else jetMatrixAction a (-c) (-b) d

def jetDirection (reverse : Bool) (p : K) : K × K :=
  if reverse then (-p,1) else (1,-p)

set_option maxHeartbeats 800000 in
/-- Forward and reverse small-coordinate prefixes obey the same
quadratic loss. In the forward convention the input matrix describes
the dual recurrence, with the off-diagonal signs interchanged. -/
theorem jet_transfer_prefix_bound
    (reverse : Bool) (ι : ℝ →+* K) (hι : ∀ r : ℝ, ‖ι r‖ = |r|)
    {q x : K} {a b c d : K[X]} (w : K⟦X⟧)
    {κ R G s S M P M' : ℝ} {D L Ldet : ℕ}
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
    (hM' : 1 ≤ M') (hM'K : 2*((L : ℝ)+1)*M ≤ M')
    (hM'P : (((Ldet : ℝ)+1)*P+((L : ℝ)+1)*M*(M*Real.exp (3*((L : ℝ)+2)))) /
      (‖d.coeff 0‖/2) ≤ M') :
    let n := jetStop s S
    let atPoint (t : K[X]) (i : ℕ) := t.eval (jetPoint q x i)
    let p := jetAt w D s q x
    let C₀ := ((D : ℝ)*Real.log G+κ)/2+3*D
    ‖jetIterate (fun i => jetDirectionalAction reverse
      (atPoint a i) (atPoint b i) (atPoint c i) (atPoint d i)) 0 n (jetDirection reverse (p 0))‖ ≤
      (2*M')^n * max (Real.exp ((κ*D)*(s-2*n)^2/4)*‖jetDirection reverse (p n)‖)
        ((M*Real.exp (3*((L : ℝ)+2)))*Real.exp (C₀*s)) * Real.exp (-(κ*D)*s^2/4) := by
  let n := jetStop s S
  let v (p : K[X]) (i : ℕ) := p.eval (jetPoint q x i)
  let p := jetAt w D s q x
  let A₀ := κ*D
  let B₀ := M*Real.exp (3*((L : ℝ)+2))
  let C₀ := ((D : ℝ)*Real.log G+κ)/2+3*D
  let M₀ := ((L : ℝ)+1)*M
  let P₀ := ((Ldet : ℝ)+1)*P
  let δ := ‖d.coeff 0‖/2
  have hδ : 0 < δ := div_pos (norm_pos_iff.mpr hd0) (by norm_num)
  have hA₀ : 0 ≤ A₀ := by dsimp [A₀]; positivity
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hC₀ : 0 ≤ C₀ := by
    dsimp [C₀]
    have := Real.log_nonneg hG
    positivity
  have hMK : 2*M₀ ≤ M' := by dsimp [M₀]; linarith
  have hMP : (P₀+M₀*B₀)/δ ≤ M' := hM'P
  have hData (i : ℕ) (hi : i < n) := jetTransfer_factor_bounds w hκ hR hG hM hP hD hS hs
    hq hx hrG hrqG hsmall hden hcut hdet hb0 hd0 ha hb hc hd hDegDet hA hB hC hD'
    hCoefDet hcoef hw i hi
  cases reverse
  · change ‖jetIterate (fun i => jetMatrixAction (v a i) (-v c i) (-v b i) (v d i))
      0 n (1,-p 0)‖ ≤ _
    refine forward_product_direction_bound ι hι (v a) (fun i => -v c i) (fun i => -v b i)
      (v d) p n s A₀ B₀ C₀ M₀ P₀ δ M' hA₀ hB₀ hC₀ hδ hM' hMK hMP
      (fun i hi => (hData i hi).1) ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨ha', hb', hc', hd'⟩ := (hData i hi).2.1
      exact ⟨ha', by simpa only [norm_neg] using hc', by simpa only [norm_neg] using hb', hd'⟩
    · intro i hi
      have he : v a i*v d i-(-v c i)*(-v b i) = v a i*v d i-v b i*v c i := by ring
      rw [he]
      exact (hData i hi).2.2.1
    · intro i hi
      rw [neg_mul, ← sub_eq_add_neg]
      exact (hData i hi).2.2.2.1
    · intro i hi
      rw [neg_neg, neg_mul, sub_neg_eq_add]
      exact (hData i hi).2.2.2.2
  · change ‖jetIterate (fun i => jetMatrixAction (v d i) (-v b i) (-v c i) (v a i))
      0 n (-p 0,1)‖ ≤ _
    exact reverse_product_direction_bound ι hι (v a) (v b) (v c) (v d) p n s A₀ B₀ C₀ M₀ P₀ δ M'
      hA₀ hB₀ hC₀ hδ hM' hMK hMP (fun i hi => (hData i hi).1)
      (fun i hi => (hData i hi).2.1) (fun i hi => (hData i hi).2.2.1)
      (fun i hi => (hData i hi).2.2.2.1) (fun i hi => (hData i hi).2.2.2.2)

end Thin
