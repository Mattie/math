module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
Exact arithmetic for the fixed interior gap, with the analytic obligations exposed.
The rational enclosure below is a proposed certificate value. This file does not
prove that it bounds the signed residue-count integral. The zero-order constant
is related to its defining minimization integral by an explicit hypothesis here;
the companion `CutoffOrigin` module proves that identity.
-/

namespace LambertGap.Cutoff

noncomputable section
open MeasureTheory

def width : ℝ := 7 / 100
def split : ℝ := 1 / 1000
def gap : ℝ := 16 / 1000
def radius : ℝ := 1 + width

def A : ℝ := 21866881 / 187500000

def E : ℝ := 1 / 2 + 2 * width + 2 * width ^ 2 + width ^ 3 / 3 +
  gap * (radius - split) ^ 2

def K : ℝ := 1 / 3 + width + width ^ 2 - width ^ 3 / 3 +
  gap * (radius ^ 2 - max width split ^ 2) +
  gap ^ 2 * (radius - max width split) - gap * (max (width - split) 0) ^ 2

theorem E_eq : E = 250574441 / 375000000 := by
  norm_num [E, width, split, gap, radius]

theorem K_eq : K = 53317353 / 125000000 := by
  norm_num [K, width, split, gap, radius]

def integralUpper : ℝ := 2578423913178113414079 / 10000000000000000000000
def target : ℝ := 5737198119 / 10000000000
def piLower : ℝ := 3.14159265358979323846

theorem piLower_lt : piLower < Real.pi := Real.pi_gt_d20

theorem denominator_pos : 0 < K + E := by rw [K_eq, E_eq]; norm_num

theorem rational_margin :
    target < (A + E - 6 * integralUpper / piLower ^ 2) / (K + E) := by
  rw [K_eq, E_eq]
  norm_num [target, A, integralUpper, piLower]

/-- Arithmetic consequence of an upper bound on the actual signed integral. -/
theorem cutoff_of_integral_le {I : ℝ} (hI : I ≤ integralUpper) :
    target < (A + E - 6 * I / Real.pi ^ 2) / (K + E) := by
  have hp : 0 < piLower := by norm_num [piLower]
  have hps : piLower ^ 2 ≤ Real.pi ^ 2 := by
    nlinarith [piLower_lt]
  have hu : 0 ≤ 6 * integralUpper := by norm_num [integralUpper]
  have hdiv : 6 * I / Real.pi ^ 2 ≤ 6 * integralUpper / piLower ^ 2 :=
    (div_le_div_of_nonneg_right (by linarith) (sq_nonneg Real.pi)).trans
      (div_le_div_of_nonneg_left hu (sq_pos_of_pos hp) hps)
  exact rational_margin.trans_le
    (div_le_div_of_nonneg_right (by linarith) (le_of_lt denominator_pos))

/-- Number of lattice points `z + j*t` in the half-open interval `[lo,hi)`.
For `t > 0` this ceiling difference counts exactly the integer values of `j`.
The signed integral uses `0 ≤ z < t` and nonnegative interval endpoints. -/
def intervalCount (lo hi t z : ℝ) : ℤ :=
  ⌈(hi - z) / t⌉ - ⌈(lo - z) / t⌉

def residueCount (t z : ℝ) : ℤ :=
  intervalCount 0 (split + width) t z +
  intervalCount (split + width + gap) (1 + 2 * width + gap) t z

def collisionCost (n : ℤ) : ℤ := (n / 2) * (n - n / 2 - 1)

def collisionIntegral (t : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..t, (collisionCost (residueCount t z) : ℝ)

def highCount (t : ℝ) : ℝ :=
  max (split - t) 0 + min (radius - split) (max (radius + gap - t) 0)

/-- The signed totient integral before multiplication by `6 / π²`. -/
def signedIntegral : ℝ :=
  ∫ t in (0 : ℝ)..(radius + gap), t * min (2 * highCount t) (1 - collisionIntegral t)

/-- Optimal relaxed active-path count from the zero-order calculation. -/
def activePaths (k u : ℝ) : ℝ :=
  min k (min u (max (u / 2) (min (u - split) ((u + gap) / 2))))

def originCost (k u : ℝ) : ℝ :=
  let d := activePaths k u
  ((u - d) ^ 2 + d ^ 2) / 2 + gap * max (u - d - split) 0

/-- The exact piecewise origin integral, including its border cost. -/
def originConstant : ℝ :=
  (∫ x in (0 : ℝ)..split, originCost x (1 - x)) +
  (∫ x in split..(1 : ℝ), originCost (x + gap) (1 - x)) +
  (∫ x in split..(split + gap), originCost x (1 - split)) -
  width ^ 2 - 2 * width ^ 3 / 3 - gap * width ^ 2

def analyticCutoff : ℝ :=
  (originConstant + E - 6 * signedIntegral / Real.pi ^ 2) / (K + E)

/-- Precisely the two analytic obligations still needed by this certificate. -/
theorem analyticCutoff_gt_of_bounds
    (hOrigin : A ≤ originConstant)
    (hIntegral : signedIntegral ≤ integralUpper) : target < analyticCutoff := by
  have h := cutoff_of_integral_le hIntegral
  exact h.trans_le (div_le_div_of_nonneg_right (by linarith) (le_of_lt denominator_pos))

end
end LambertGap.Cutoff
