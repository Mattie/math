import LowerJetBridge
import LowerMoments
import MeanInterpolation
import PiExchangeComplexity.Tuples

namespace PiClose

open scoped BigOperators
open OAI.PiExponent

noncomputable section

theorem lower_share_of_log_cofactor (q c g n : ℕ) (hc : 0 < c) (hg : 0 < g)
    (hqg : q = c * g ^ n) (δ : ℝ) (hδ : Real.log (c : ℝ) ≤ δ * Real.log (q : ℝ)) :
    (1 - δ) * Real.log (q : ℝ) ≤ (n : ℝ) * Real.log (g : ℝ) := by
  have hlog : Real.log (q : ℝ) = Real.log (c : ℝ) + (n : ℝ) * Real.log (g : ℝ) := by
    rw [hqg, Nat.cast_mul, Nat.cast_pow, Real.log_mul (by exact_mod_cast hc.ne')
      (pow_ne_zero _ (by exact_mod_cast hg.ne')), Real.log_pow]
  linarith only [hδ, hlog]

theorem lower_roundedLog_pos {q : ℕ} (hq : 2 ≤ q) : 0 < PiExchange.weight q := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  exact (Real.log_pos hq').trans_le (Nat.le_ceil _)

theorem lower_log_le_roundedLog (q : ℕ) : Real.log (q : ℝ) ≤ PiExchange.weight q :=
  Nat.le_ceil _

variable {m K : ℕ} {κ H w : ℚ} {v x : Fin m → ℚ}

def lowerBasisClearingCost (r : Fin m → ℂ) (hκ : 0 < κ) (hv : ∀ a, 0 < v a)
    (b : LowerBasis K r κ H w v x) : ℝ :=
  lowerClearingCost (fun i a => lowerBasisExp r hκ hv b i a.succ)

theorem sameBasis_finite_arithmetic (p : Fin m → ℤ) (q c n : Fin m → ℕ)
    (g : ℕ) (hq : ∀ a, 0 < q a) (hg : 1 ≤ g) (hqg : ∀ a, q a = c a * g ^ n a)
    (hK : 0 < K) (hκ : 0 < κ) (hv : ∀ a, 0 < v a) (hH : 0 < H)
    (U B : ℝ) (hw : 0 < w) (hx : ∀ a, 0 < x a)
    (hlog : ∀ a, Real.log (q a) ≤ x a) (hU0 : 0 ≤ U) (hU1 : U ≤ 1)
    (hshare : ∀ a, U * Real.log (q a) ≤ (n a : ℝ) * Real.log g)
    (b : LowerBasis K (MatrixArithmetic.rationalCenters p q) κ H w v x)
    [Fintype (JetRows K (Fin.cons κ v) H)] [DecidableEq (JetRows K (Fin.cons κ v) H)]
    (hdet : b.matrix.det ≠ 0) :
    (∀ a, (∑ i : UpperRows K (κ : ℝ) (fun k => (v k : ℝ)) (H : ℝ),
      lowerRowExponent i a) ≤ ∑ i, lowerBasisExp _ hκ hv b i a.succ) ∧
      -meanDegree b + U * B + (1-U) *
          lowerMeanRow K κ (fun a => (v a : ℝ)) (fun a => (x a : ℝ)) H -
        lowerBasisClearingCost _ hκ hv b -
        U * lowerDeficitBound K κ (fun a => (v a : ℝ)) w (fun a => (x a : ℝ)) B H ≤
          Real.log ‖b.matrix.det‖ / lowerScale K κ (fun a => (v a : ℝ)) H := by
  have h := sameMinor_finite_arithmetic p q c n g hq hg hqg hK
    (show (0 : ℝ) < κ by exact_mod_cast hκ)
    (fun a => show (0 : ℝ) < v a by exact_mod_cast hv a)
    (show (0 : ℝ) < H by exact_mod_cast hH)
    (fun a => (x a : ℝ)) w U B (by exact_mod_cast hw)
    (fun a => by exact_mod_cast hx a) hlog hU0 hU1 hshare
    (fun i => lowerBasisExp _ hκ hv b i 0) (fun i a => lowerBasisExp _ hκ hv b i a.succ)
    ((lowerBasisDet_eq _ hκ hv b).trans_ne hdet)
  rw [lowerBasisDegree_eq _ hκ hv b, lowerBasisDet_eq _ hκ hv b] at h
  exact h

theorem lowerBasisClearingCost_le (r : Fin m → ℂ) (hK : 0 < K)
    (hκ : 0 < κ) (hv : ∀ a, 0 < v a) (hH : 0 < H)
    (b : LowerBasis K r κ H w v x) (C : ℝ)
    (hα : ∀ a, (∑ i : UpperRows K (κ : ℝ) (fun k => (v k : ℝ)) (H : ℝ),
      lowerRowExponent i a) ≤ ∑ i, lowerBasisExp r hκ hv b i a.succ)
    (hC : ∀ a, Real.log (lowerLCM (lowerTruncation (κ : ℝ) (fun a => (v a : ℝ))) a) ≤
      C * (x a : ℝ)) :
    lowerBasisClearingCost r hκ hv b ≤
      C * (meanDegree b - meanPower b 0 -
        lowerMeanRow K κ (fun a => (v a : ℝ)) (fun a => (x a : ℝ)) H) := by
  have h := lowerClearingCost_le (fun a => (x a : ℝ)) (w : ℝ) hK
    (show (0 : ℝ) < κ by exact_mod_cast hκ)
    (fun a => show (0 : ℝ) < v a by exact_mod_cast hv a)
    (show (0 : ℝ) < H by exact_mod_cast hH)
    (fun i => lowerBasisExp r hκ hv b i 0) (fun i a => lowerBasisExp r hκ hv b i a.succ) hα hC
  rw [lowerBasisDegree_eq r hκ hv b, lowerBasisPower_eq r hκ hv b] at h
  exact h

#print axioms sameBasis_finite_arithmetic
#print axioms lowerBasisClearingCost_le
#print axioms sameMinor_eventually_arithmetic
#print axioms sameMinor_ordinary_arithmetic
#print axioms lower_tendsto_mean_row

end

end PiClose
