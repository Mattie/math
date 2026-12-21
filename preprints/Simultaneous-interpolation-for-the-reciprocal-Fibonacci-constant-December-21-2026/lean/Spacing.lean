module

public import DensityBound
public import Mathlib.Tactic.LinearCombination

@[expose] public section

open Filter
noncomputable section
namespace FibonacciSpacing

-- Affine interpolation of two admissible widths.
theorem width {f g y Y u z : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1)
    (hy : y ≤ z) (hY : Y ≤ z) (hr : f * Y ≤ g * y) :
    (1-u)*y + u*Y ≤ z ∧
    f * ((1-u)*y + u*Y) ≤ ((1-u)*f + u*g)*y := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hy)]
  · nlinarith [mul_le_mul_of_nonneg_left hr hu]

def area (t y s : ℝ) := 2*t*y-s*y^2

theorem mean_gain (f g y Y s : ℝ) :
    (area f y s + 4 * area ((f+g)/2) ((y+Y)/2) s + area g Y s)/6 =
      y*(f+g-s*y)+(Y-y)*(f+2*g-s*(2*y+Y))/3 := by
  unfold area
  ring

def advantage (H E j t : ℝ) := (H+E)*(t^2-1)+j*(t-1)

theorem exchange {f t v H E j a b : ℝ}
    (ht : f ≤ t) (hv : t < v) (h : 0 ≤ H+E)
    (hab : a-b < 2*f*(H+E)+j) :
    advantage H E j t - a*t - b*v < advantage H E j v - a*v - b*t := by
  have hx : 0 < (H+E)*(v+t)+j-a+b := by
    nlinarith [mul_nonneg h (show 0 ≤ v+t-2*f by linarith)]
  unfold advantage
  nlinarith [mul_pos (sub_pos.mpr hv) hx]

def extra (M q : ℝ) := M*q^2-2*q^3/3+(M-q)^3/3

theorem integral_identity {M f g q : ℝ} (hg : g=f+2*M) :
    g*q^2/2-2*q^3/3+(g-2*q)*(M-q)^2/2-2*(M-q)^3/3 =
    f*(q^2+(M-q)^2)/2+extra M q := by
  rw [hg]
  unfold extra
  ring

def loss (M f W C r q : ℝ) :=
  f*(q^2+(M-q)^2)/2+W*q+C*(q-r/2)^2

theorem sorted_loss {M f W C r p q : ℝ}
    (hq : 0 ≤ q) (hu : q ≤ M) (hv : p ≤ M)
    (h : 0 < C+f-3*M) (opt : 2*(C+f)*p=f*M-W+C*r) :
    loss M f W C r p + extra M p -
        ((M-p)*(3*p-M))^2/(4*(C+f-3*M)) ≤ loss M f W C r q + extra M q := by
  let d := C+f-3*M
  let s := (M-p)*(3*p-M)
  have remn := mul_nonneg (sq_nonneg (q-p)) (show 0 ≤ 5*M-2*p-q by linarith)
  have ident : loss M f W C r q + extra M q - (loss M f W C r p + extra M p) =
      d*(q-p)^2+s*(q-p)+(q-p)^2*(5*M-2*p-q) := by
    unfold loss extra d s
    linear_combination (q-p) * opt
  have hsq : -(s^2/(4*d)) ≤ d*(q-p)^2+s*(q-p) := by
    rw [neg_le, le_div_iff₀ (show 0 < 4*d by exact mul_pos (by norm_num) h)]
    nlinarith [sq_nonneg (2*d*(q-p)+s)]
  change loss M f W C r p + extra M p - s^2/(4*d) ≤ _
  linarith

-- Exact equally spaced depth cost including both endpoint corrections.
def blockCost (g x : ℝ) := g*x^2/2-2*x^3/3
def correction (g x δ : ℝ) := δ*(x^2-g*x/2)-δ^2*x/3

theorem block_sum (g δ : ℝ) (k : ℕ) :
    (∑ i ∈ Finset.range k, δ*(i*δ)*(g-2*(i*δ))) =
      blockCost g (k*δ) + correction g (k*δ) δ := by
  induction k with
  | zero => simp [blockCost, correction]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    unfold blockCost correction
    ring

theorem two_blocks (g δ : ℝ) (k l : ℕ) :
    (∑ i ∈ Finset.range k, δ*(i*δ)*(g-2*(i*δ))) +
    (∑ i ∈ Finset.range l, δ*(i*δ)*(g-2*k*δ-2*(i*δ))) =
      (g-2*((k:ℝ)+l)*δ)*((k*δ)^2+(l*δ)^2)/2 +
      extra (((k:ℝ)+l)*δ) (k*δ) +
      correction g (k*δ) δ + correction (g-2*k*δ) (l*δ) δ := by
  rw [block_sum, block_sum]
  unfold blockCost extra
  ring

theorem corrections_vanish {δ q m : ℕ → ℝ} {p M : ℝ} (g : ℝ)
    (hδ : Filter.Tendsto δ Filter.atTop (nhds 0))
    (hq : Filter.Tendsto q Filter.atTop (nhds p))
    (hm : Filter.Tendsto m Filter.atTop (nhds M)) :
    Filter.Tendsto (fun n => correction g (q n) (δ n) +
      correction (g-2*q n) (m n-q n) (δ n)) Filter.atTop (nhds 0) := by
  have hc : ∀ {x y : ℕ → ℝ} {X Y : ℝ},
      Tendsto x atTop (nhds X) → Tendsto y atTop (nhds Y) →
      Tendsto (fun n => correction (x n) (y n) (δ n)) atTop (nhds 0) := by
    intro x y X Y hx hy
    unfold correction
    simpa only [zero_mul, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero] using
      (hδ.mul ((hy.pow 2).sub ((hx.mul hy).div_const 2))).sub
        (((hδ.pow 2).mul hy).div_const 3)
  simpa only [add_zero] using (hc (tendsto_const_nhds (x := g)) hq).add
    (hc ((tendsto_const_nhds (x := g)).sub ((tendsto_const_nhds (x := (2:ℝ))).mul hq)) (hm.sub hq))

-- All parameters are rationals. The two masses are rounded down.
namespace Numeric
def ν : ℚ := 2.759638997
def H : ℚ := 62.0319751873456019
def E : ℚ := 97.25-H
def j : ℚ := 0.182147687
def l : ℚ := 0.000622779
def r : ℚ := 0.000353368
def f := 1-l
def g := 1+r
def M := (l+r)/2
def S := M*(g+f)/2
def a : ℚ := 0.000819497
def b : ℚ := 0.00107595
def c : ℚ := 0.001949154
def e : ℚ := 0.002245454
def u : ℚ := 0.001017271
def v : ℚ := 0.002546773
def z : ℚ := 0.002932688
def i : ℚ := 0.000830866
def pos (k : ℕ) := 96*a^k+48*b^k+2*u^k+z^k+12*i^k
def neg (k : ℕ) := 24*c^k+4*e^k+2*v^k
def D := pos 1
def d := neg 1
def Wp := pos 2/2
def Wn := neg 2/2
def R := 2*j+D+d+M
def U := (S+Wp+Wn)/4
def h := (j-D-M)/2
def C := 2*f*(H+E)+j
def Wred := Wp-z^2/2
def p := (f*M-Wred+C*r)/(2*(C+f))
def T := f*(p^2+(M-p)^2)/2+Wred*p+C*(p-r/2)^2
def T₁ := M*p^2-2*p^3/3+(M-p)^3/3-((M-p)*(3*p-M))^2/(4*(C+f-3*M))
def L := (l^2*(E*(1-l/3)+j/2)+r^2*H*(1+r/3))/(l+r)
def prior := (3/(9.86960440109 : ℚ))*(288*(b+c)^3+96*(a+e)^3+128/3*(a+v)^3)
def supplement : ℚ := (3/9.86960440109)*768*(b-a)^3
def middleBonus : ℚ := (3/9.86960440109)*(32*(a+c)^3-288*a^3)
def twoBonus : ℚ := (3/9.86960440109)*((32/3)*(c+u)^3-(128/3)*u^3)
def oddBonus : ℚ := (3/9.86960440109)*(256/27)*c^3
def thirdBonus : ℚ := (3/9.86960440109)*(192/121)*c^3
def sixTailBonus : ℚ := (3/9.86960440109)*(96/49)*e^3
def eightTailBonus : ℚ := (3/9.86960440109)*(64/27)*c^3
def endOneBonus : ℚ := (3/9.86960440109)*(9/2)*v^3
def frontTwoBonus : ℚ := (3/9.86960440109)*15*(z-b)^3
def wideBonus : ℚ := (3/9.86960440109)*((3/4)*v^3+4*((z-i)^3-(z-b)^3)+((16/9)*(z-a)^3-(z-i)^3))
def sharedBonus : ℚ := (3/9.86960440109)*((3/2)*(e+u)^3-(32/3)*u^3)
def lateEightBonus : ℚ := (3/9.86960440109)*(32/27)*c^3
def lateEightFarBonus : ℚ := (3/9.86960440109)*(128/75)*c^3
def deepSixBonus : ℚ := (3/9.86960440109)*(96/169)*e^3
def lastSecondBonus : ℚ := (3/9.86960440109)*(3/8)*v^3
def lastDeepBonus : ℚ := (3/9.86960440109)*(128/147)*v^3
def lastBonus : ℚ := lastSecondBonus+lastDeepBonus
def cost := 289/12*(pos 3+neg 3)-D*Wp/2-(j+d/2)*Wn+(j+d)^3/(12*(389/2+30))-prior-supplement-middleBonus-twoBonus-oddBonus-thirdBonus-sixTailBonus-eightTailBonus-endOneBonus-frontTwoBonus-wideBonus-sharedBonus-lateEightBonus-lateEightFarBonus-deepSixBonus-lastBonus
def mass : ℚ := 0.0924304336794835
def massIncl : ℚ := mass+2664268638616374125576710/10^30
def starSaving : ℚ := 389/24*z^3+(j+M)*z^2/4-(z*Wp-pos 3/6-z^3/6)/2
def energy (B : ℚ) := R*U+cost-T-T₁-starSaving-h^3/1851+M*((H+E+j)/ν-E-j+L-B)

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem parameters :
    0 < p ∧ p < M ∧ 0 < C+f-3*M ∧ M < C ∧ S > Wp+Wn ∧
    D+M < j ∧ R < 1 ∧ 0 < M ∧ b ≥ i ∧
    (j+d)/(389/2+30) < min c (min e v) := by decide +kernel

theorem margin : energy massIncl < -11/10^13 := by decide +kernel

theorem energy_bound (B : ℚ) (hb : massIncl ≤ B) : energy B < -11/10^13 := by
  apply lt_of_le_of_lt _ margin
  unfold energy
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_sub_left hb _) (by unfold M l r; norm_num))

end Numeric
open Numeric Topology

def sumFib : ℝ := ∑' n : ℕ, 1 / (Nat.fib (n+1) : ℝ)
def Exceptional (x w : ℝ) : Prop :=
  ∃ᶠ q : ℕ in atTop, ∃ p : ℤ, x ≠ p/q ∧ |x-p/q| < (q:ℝ)^(-w)

theorem weaken {x w v : ℝ} (h : Exceptional x w) (hv : v < w) : Exceptional x v := by
  apply frequently_atTop.mpr
  intro N
  obtain ⟨q,hq,p,hne,ha⟩ := frequently_atTop.mp h (max N 1)
  have h1 : (1:ℝ) ≤ q := by exact_mod_cast (le_max_right N 1).trans hq
  exact ⟨q,(le_max_left _ _).trans hq,p,hne,
    ha.trans_le (Real.rpow_le_rpow_of_exponent_le h1 (neg_le_neg hv.le))⟩

end FibonacciSpacing
