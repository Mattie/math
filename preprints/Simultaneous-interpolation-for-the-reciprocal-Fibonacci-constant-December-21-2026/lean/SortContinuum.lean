module

public import SortBlocks

@[expose] public section

noncomputable section
namespace FibonacciSort
open Finset
open FibonacciSpacing

def quadBlock (A B C q δ : ℝ) :=
  A*q+B*(q^2-q*δ)/2+C*(2*q^3-3*q^2*δ+q*δ^2)/6

theorem sum_quadBlock (A B C δ : ℝ) (k : ℕ) :
    (∑ i ∈ range k, δ*(A+B*((i:ℝ)*δ)+C*((i:ℝ)*δ)^2)) =
      quadBlock A B C ((k:ℝ)*δ) δ := by
  induction k with
  | zero => simp [quadBlock]
  | succ k ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    unfold quadBlock
    ring

def scalarQ (H E j G q δ : ℝ) :=
  quadBlock (H*G^2-(H+E+j)) (-4*H*G) (4*H) q δ

def scalarE (E j G l δ : ℝ) :=
  quadBlock (-E*G^2-j*G) (4*E*G+2*j) (-4*E) l δ

def blockValue (H E j G δ q l : ℝ) :=
  scalarQ H E j G q δ + scalarE E j (G-2*q) l δ -
    (blockCost G q + correction G q δ + blockCost (G-2*q) l + correction (G-2*q) l δ)

theorem weightedBlocks_formula (H E j G δ : ℝ) (k l : ℕ) :
    weightedBlocks H E j G δ k l = blockValue H E j G δ ((k:ℝ)*δ) ((l:ℝ)*δ) := by
  have hQ (i : ℕ) : δ*sampleScore H E j (G-2*(i:ℝ)*δ) true ((i:ℝ)*δ) =
      δ*((H*G^2-(H+E+j))+(-4*H*G)*((i:ℝ)*δ)+(4*H)*((i:ℝ)*δ)^2) -
        δ*((i:ℝ)*δ)*(G-2*((i:ℝ)*δ)) := by
    unfold sampleScore
    simp only [ite_true]
    ring
  let G' := G-2*(k:ℝ)*δ
  have hE (i : ℕ) : δ*sampleScore H E j (G'-2*(i:ℝ)*δ) false ((i:ℝ)*δ) =
      δ*((-E*G'^2-j*G')+(4*E*G'+2*j)*((i:ℝ)*δ)+(-4*E)*((i:ℝ)*δ)^2) -
        δ*((i:ℝ)*δ)*(G'-2*((i:ℝ)*δ)) := by
    unfold sampleScore
    simp only [Bool.false_eq_true,ite_false]
    ring
  unfold weightedBlocks
  change (∑ i ∈ range k, δ*sampleScore H E j (G-2*(i:ℝ)*δ) true ((i:ℝ)*δ)) +
    (∑ i ∈ range l, δ*sampleScore H E j (G'-2*(i:ℝ)*δ) false ((i:ℝ)*δ)) = _
  simp_rw [hQ,hE,sum_sub_distrib,sum_quadBlock,block_sum]
  unfold blockValue scalarQ scalarE G'
  ring

theorem continuum_scalar {H E j f g M r L : ℝ} (hfg : g=f+2*M) (hgr : g=1+r)
    (hf1 : f ≤ 1) (hHE : 0 ≤ H+E) {q : ℝ} (hq : q ≤ M)
    (hL : 2*M*L = (1-f)^2*(E*(1-(1-f)/3)+j/2)+r^2*H*(1+r/3)) :
    scalarQ H E j g q 0+scalarE E j (g-2*q) (M-q) 0 ≤
      M*(-E-j+L)-(2*f*(H+E)+j)*(q-r/2)^2 := by
  have hbase : scalarQ H E j g (r/2) 0+scalarE E j (g-2*(r/2)) (M-r/2) 0 =
      M*(-E-j+L) := by
    have hf : f = 1+r-2*M := by linarith
    rw [hf] at hL
    rw [hgr]
    unfold scalarQ scalarE quadBlock
    linear_combination -(1/2:ℝ)*hL
  have hdiff :
      (scalarQ H E j g q 0+scalarE E j (g-2*q) (M-q) 0) -
      (scalarQ H E j g (r/2) 0+scalarE E j (g-2*(r/2)) (M-r/2) 0) =
      -(q-r/2)^2 *((2*(H+E)+j)-4/3*(H+E)*(q-r/2)) := by
    rw [hgr]
    unfold scalarQ scalarE quadBlock
    ring
  have hGap : (2*f*(H+E)+j) ≤ 2*(H+E)+j-4/3*(H+E)*(q-r/2) := by
    nlinarith [mul_nonneg hHE (show 0 ≤ 2*(1-f)-4/3*(q-r/2) by linarith)]
  rw [hbase] at hdiff
  nlinarith [mul_nonneg (sub_nonneg.mpr hGap) (sq_nonneg (q-r/2))]

theorem block_continuum_bound {H E j f g M r L W p : ℝ}
    (hfg : g=f+2*M) (hgr : g=1+r) (hf1 : f ≤ 1) (hHE : 0 ≤ H+E)
    (hL : 2*M*L = (1-f)^2*(E*(1-(1-f)/3)+j/2)+r^2*H*(1+r/3))
    {q : ℝ} (hq : 0 ≤ q) (hqM : q ≤ M) (hpM : p ≤ M)
    (hC : 0 < 2*f*(H+E)+j+f-3*M)
    (hopt : 2*(2*f*(H+E)+j+f)*p=f*M-W+(2*f*(H+E)+j)*r) :
    blockValue H E j g 0 q (M-q)-q*W ≤ M*(-E-j+L) -
      loss M f W (2*f*(H+E)+j) r p - extra M p +
        ((M-p)*(3*p-M))^2/(4*(2*f*(H+E)+j+f-3*M)) := by
  have hscalar := continuum_scalar hfg hgr hf1 hHE hqM hL
  have hcost : blockCost g q+blockCost (g-2*q) (M-q) =
      f*(q^2+(M-q)^2)/2+extra M q := by
    unfold blockCost
    convert integral_identity (q:=q) hfg using 1
    ring
  have hmin := sorted_loss hq hqM hpM hC hopt
  unfold blockValue
  simp only [correction,zero_mul,zero_pow (by decide : 2 ≠ 0),zero_div,sub_zero,add_zero]
  rw [hcost]
  unfold loss at hmin ⊢
  linarith

end FibonacciSort
