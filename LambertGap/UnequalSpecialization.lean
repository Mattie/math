module

public import LambertGap.AllowanceTail
public import LambertGap.OriginCubic
public import LambertGap.UnequalInfinity

@[expose] public section

/-! The finite logarithmic bound for the integer evaluation. -/
namespace LambertGap.RootLocal

open Polynomial

/-- The unequal determinant evaluated at the given real parameters. -/
noncomputable def unequalDeterminantValue (n : ℕ) (p Y : ℝ) : ℝ :=
  (Matrix.of fun i j => borderedEntry p Y (unequalRow n i) (unequalCol n j)).det

/-- The degree of the signed cyclotomic product for the unequal shape. -/
def unequalSignedDegree (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (174*n-1), (i+1).totient *
    signedAllowance (unequalRow n) (unequalCol n) (i+1)

/-- The logarithmic budget before taking asymptotics, with the normalization
exponent supplied by the cubic origin bound. -/
theorem exists_unequal_polynomial_log_bound (n : ℕ) (c d : ℤ) (hd : d ≠ 0)
    {p b : ℝ} (hp : 1 < p) (hb : 1 ≤ b)
    (hΔ : unequalDeterminantValue n p ((c : ℝ) / (d : ℝ)) ≠ 0) :
    ∃ P : ℤ[X], P.eval₂ (Int.castRingHom ℝ) p ≠ 0 ∧
      Real.log |P.eval₂ (Int.castRingHom ℝ) p| + P.natDegree * Real.log b ≤
        (160 * n : ℝ) * Real.log (d : ℝ) +
        (3418936 * (n : ℝ)^3 - 29669 * (n : ℝ)^2 + 59 * n)/2 * Real.log b +
        ((unequalSignedDegree n : ℝ) - Origin.unequalNormalizationExponent n) *
          (Real.log p + Real.log b) +
        Real.log |unequalDeterminantValue n p ((c : ℝ) / (d : ℝ))| +
        (1 - p⁻¹)⁻¹ ^ 2 * (155000 * (n : ℝ)^2 * (harmonic (174*n-1) : ℝ)) := by
  let L := 174*n-1
  let a := signedAllowance (unequalRow n) (unequalCol n)
  let Y := (c : ℝ) / (d : ℝ)
  let N := Origin.unequalNormalizationExponent n
  let f := Int.castRingHom ℝ
  let F := rationalDeterminant Y (unequalRow n) (unequalCol n)
  let D := signedCyclotomic ℝ L a
  let E := signedCyclotomicValue p L a
  let Δ := unequalDeterminantValue n p Y
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hgeom := geometric_nonzero_of_one_lt hp
  have hF : F ≠ 0 := by
    intro hz
    have he := eval_rationalDeterminant p Y hp0.ne' hgeom (unequalRow n) (unequalCol n)
    change RatFunc.eval (RingHom.id ℝ) p F = Δ at he
    rw [hz, RatFunc.eval_zero] at he
    exact hΔ he.symm
  have horder := (WithTop.coe_le_coe.mpr (Origin.unequalNormalizationExponent_le_originCost n)).trans
    (Origin.orderTop_unequal_origin n Y)
  obtain ⟨P, hP⟩ := exists_normalizedSignedClearedPolynomial f Int.cast_injective d c hd0
    (unequalRow n) (unequalCol n) L (9*n) (8*n) (fun i => (unequalRow_bounds n i).1)
    (fun i => (unequalCol_bounds n i).1) (fun i => (unequalRow_bounds n i).2)
    (fun i => (unequalCol_bounds n i).2) N horder
  change RatFunc.X ^ N * algebraMap ℝ[X] (RatFunc ℝ) (P.map f) =
    RatFunc.C (d : ℝ) ^ coreHeight (unequalRow n) (unequalCol n) * D * F at hP
  rw [coreHeight_unequal] at hP
  have hI := natDegree_of_normalized_identity P N (160*n) L (d : ℝ) hd0 a F hF hP
  have hD : D.intDegree = unequalSignedDegree n := intDegree_signedCyclotomic L a
  rw [hD] at hI
  have hK := twice_intDegree_unequal_le Y n hF
  have hK' : (F.intDegree : ℝ) ≤
      (3418936 * (n : ℝ)^3 - 29669 * (n : ℝ)^2 + 59 * n)/2 := by
    apply (le_div_iff₀ (by norm_num)).mpr
    rw [mul_comm]
    exact_mod_cast hK
  have hI' : (P.natDegree : ℝ) + N = unequalSignedDegree n + F.intDegree := by exact_mod_cast hI
  have hI'' := mul_le_mul_of_nonneg_right
    (show (P.natDegree : ℝ) ≤
        (3418936 * (n : ℝ)^3 - 29669 * (n : ℝ)^2 + 59 * n)/2 +
          ((unequalSignedDegree n : ℝ) - N) by linarith only [hI', hK'])
    (Real.log_nonneg hb)
  have hEval := eval_normalizedSignedPolynomial_identity f P p (d : ℝ) Y hp0.ne' hgeom
    (unequalRow n) (unequalCol n) N (160*n) L a hP
  change p^N * P.eval₂ f p = (d : ℝ)^(160*n) * E * Δ at hEval
  have hE : E ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _
      (cyclotomic_eval_ne_zero_of_geometric p hgeom (i+1) (Nat.succ_pos i))
  have hRight : (d : ℝ)^(160*n) * E ≠ 0 := mul_ne_zero (pow_ne_zero _ hd0) hE
  have hne : P.eval₂ f p ≠ 0 := by
    intro he
    rw [he, mul_zero] at hEval
    exact (mul_ne_zero hRight hΔ) hEval.symm
  have hlog := congrArg Real.log hEval
  rw [Real.log_mul (pow_ne_zero _ hp0.ne') hne, Real.log_mul hRight hΔ,
    Real.log_mul (pow_ne_zero _ hd0) hE, Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  have hg := abs_log_signedCyclotomicValue_sub_intDegree_mul_log_le hp L a
  change |Real.log E - D.intDegree * Real.log p| ≤ _ at hg
  rw [hD] at hg
  have hm := mul_le_mul_of_nonneg_left (sum_abs_signedAllowance_unequal_le n)
    (sq_nonneg ((1 - p⁻¹)⁻¹))
  have hG := (le_abs_self _).trans (hg.trans hm)
  refine ⟨P, hne, ?_⟩
  rw [Real.log_abs, Real.log_abs]
  change Real.log (P.eval₂ f p) + P.natDegree * Real.log b ≤
    (160 * n : ℝ) * Real.log (d : ℝ) +
      (3418936 * (n : ℝ)^3 - 29669 * (n : ℝ)^2 + 59 * n)/2 * Real.log b +
      ((unequalSignedDegree n : ℝ) - N) * (Real.log p + Real.log b) + Real.log Δ +
      (1 - p⁻¹)⁻¹ ^ 2 * (155000 * (n : ℝ)^2 * (harmonic (174*n-1) : ℝ))
  linarith only [hlog, hG, hI'']

end LambertGap.RootLocal
