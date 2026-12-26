import ResidualTaylor
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace PiClose
open Real
open scoped BigOperators

noncomputable def hazardExpectation {Ω : Type*} (p f : Ω → ℝ) : ℝ :=
  ∑' a, p a * f a

noncomputable def hazardResidualMean {Ω : Type*} {m : ℕ}
    (p : Ω → ℝ) (L : Ω → Fin m → ℝ) : ℝ :=
  (∑ i, hazardExpectation p (fun a => hazardTaylorResidual (L a i))) / m

private theorem hazard_expect_summable {Ω : Type*} {p f : Ω → ℝ} {C : ℝ}
    (hp : ∀ a, 0 ≤ p a) (hs : Summable p) (hf : ∀ a, |f a| ≤ C) :
    Summable (fun a => p a * f a) := by
  apply Summable.of_norm_bounded (hs.mul_right C)
  intro a
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp a)]
  exact mul_le_mul_of_nonneg_left (hf a) (hp a)

private theorem hazard_expect_mono {Ω : Type*} {p f g : Ω → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hf : Summable (fun a => p a * f a))
    (hg : Summable (fun a => p a * g a)) (hfg : ∀ a, f a ≤ g a) :
    hazardExpectation p f ≤ hazardExpectation p g :=
  hf.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (hfg a) (hp a)) hg

private theorem hazard_expect_affine {Ω : Type*} {p f : Ω → ℝ} (c d : ℝ)
    (hs : Summable p) (ht : (∑' a, p a) = 1)
    (hf : Summable (fun a => p a * f a)) :
    hazardExpectation p (fun a => c * f a + d) = c * hazardExpectation p f + d := by
  unfold hazardExpectation
  simp only [mul_add, show ∀ a, p a * (c * f a) = c * (p a * f a) by intro a; ring]
  rw [(hf.mul_left c).tsum_add (hs.mul_right d), tsum_mul_left, tsum_mul_right, ht, one_mul]

theorem hazardResidualMean_nonneg {Ω : Type*} {m : ℕ} {p : Ω → ℝ}
    (hp : ∀ a, 0 ≤ p a) (L : Ω → Fin m → ℝ) : 0 ≤ hazardResidualMean p L := by
  unfold hazardResidualMean hazardExpectation
  exact div_nonneg (Finset.sum_nonneg fun i _ =>
    tsum_nonneg fun a => mul_nonneg (hp a) (hazardTaylorResidual_nonneg _)) (Nat.cast_nonneg _)

noncomputable def hazardResidualSlack (m n : ℕ) (A B e δ : ℝ) : ℝ :=
  (exp (B + δ) / 2 * ((max A e + δ) * (δ + 2 * m * (A + δ)) +
    (B + δ)^2 * n)) / m

/-- Uniform box and approximate centering imply the two-piece Taylor bound at fixed slack. -/
theorem hazardResidualMean_le_slack {Ω : Type*} {m : ℕ}
    (p : Ω → ℝ) (L : Ω → Fin m → ℝ) (b : Fin m → ℝ)
    {A B e δ : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (hδ : 0 ≤ δ)
    (hb : ∀ i, |b i| ≤ B)
    (hp : ∀ a, 0 ≤ p a) (hs : Summable p) (ht : (∑' a, p a) = 1)
    (hbox : ∀ a i, -A - δ ≤ L a i ∧ L a i ≤ b i + δ)
    (hcenter : (∑ i, hazardExpectation p (fun a => L a i)) ≤ δ) :
    hazardResidualMean p L ≤
      hazardResidualSlack m (Finset.univ.filter fun i => e < |b i|).card A B e δ := by
  classical
  let B' := B + δ
  let M := max A e + δ
  let k := exp B' / 2
  let bad (i : Fin m) : ℝ := if e < |b i| then B'^2 else 0
  have hM : 0 ≤ M := add_nonneg (hA.trans (le_max_left _ _)) hδ
  have hk : 0 ≤ k := by positivity
  have hL (a : Ω) (i : Fin m) : |L a i| ≤ B' := by
    apply abs_le.mpr
    exact ⟨(by dsimp [B']; linarith : -B' ≤ -A - δ).trans (hbox a i).1,
      (hbox a i).2.trans (add_le_add (le_abs_self _ |>.trans (hb i)) le_rfl)⟩
  have hLabs (a : Ω) (i : Fin m) : |L a i| ≤ L a i + 2 * (A + δ) := by
    rw [abs_le]
    constructor <;> linarith [(hbox a i).1]
  have hsmall (i : Fin m) (hi : ¬ e < |b i|) (a : Ω) : |L a i| ≤ M := by
    apply abs_le.mpr
    have hlow := le_max_left A e
    have hhigh := (le_abs_self (b i)).trans ((le_of_not_gt hi).trans (le_max_right A e))
    exact ⟨(by dsimp [M]; linarith : -M ≤ -A - δ).trans (hbox a i).1,
      (hbox a i).2.trans (add_le_add hhigh le_rfl)⟩
  have hsL (i : Fin m) := hazard_expect_summable hp hs (fun a => hL a i)
  have hsAbs (i : Fin m) : Summable (fun a => p a * |L a i|) :=
    hazard_expect_summable hp hs (fun a => by simpa only [abs_abs] using hL a i)
  have hAbs (i : Fin m) :
      hazardExpectation p (fun a => |L a i|) ≤
      hazardExpectation p (fun a => L a i) + 2 * (A + δ) := by
    have hs' : Summable (fun a => p a * (L a i + 2 * (A + δ))) := by
      simpa only [mul_add] using (hsL i).add (hs.mul_right (2 * (A + δ)))
    have hh := hazard_expect_mono hp (hsAbs i) hs' (fun a => hLabs a i)
    have hformula := hazard_expect_affine 1 (2 * (A + δ)) hs ht (hsL i)
    simp only [one_mul] at hformula
    exact hh.trans_eq hformula
  have hAbsTotal : (∑ i, hazardExpectation p (fun a => |L a i|)) ≤ δ + 2 * m * (A + δ) := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hAbs i)
    rw [Finset.sum_add_distrib] at hh
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    linarith only [hh, hcenter]
  have hpoint (i : Fin m) (a : Ω) :
      hazardTaylorResidual (L a i) ≤ k * (M * |L a i| + bad i) := by
    have hTaylor := hazardTaylorResidual_le (hL a i)
    apply hTaylor.trans
    apply mul_le_mul_of_nonneg_left _ hk
    by_cases hi : e < |b i|
    · simp only [bad, ite_eq_left hi]
      have h := pow_le_pow_left₀ (abs_nonneg _) (hL a i) 2
      rw [sq_abs] at h
      exact h.trans (le_add_of_nonneg_left (mul_nonneg hM (abs_nonneg _)))
    · simp only [bad, ite_eq_right hi, add_zero]
      rw [← sq_abs]
      nlinarith [mul_le_mul_of_nonneg_right (hsmall i hi a) (abs_nonneg (L a i))]
  have hE (i : Fin m) :
      hazardExpectation p (fun a => hazardTaylorResidual (L a i)) ≤
      k * (M * hazardExpectation p (fun a => |L a i|) + bad i) := by
    have hsR : Summable (fun a => p a * hazardTaylorResidual (L a i)) :=
      hazard_expect_summable hp hs fun a => by
        rw [abs_of_nonneg (hazardTaylorResidual_nonneg _)]
        exact (hazardTaylorResidual_le (hL a i)).trans
          (mul_le_mul_of_nonneg_left
            (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hL a i) 2) hk)
    have hsG : Summable (fun a => p a * (k * (M * |L a i| + bad i))) := by
      have h := (((hsAbs i).mul_left M).add (hs.mul_right (bad i))).mul_left k
      convert h using 1
      ext a
      ring
    have hmono := hazard_expect_mono hp hsR hsG (hpoint i)
    apply hmono.trans_eq
    have heq (a : Ω) : k * (M * |L a i| + bad i) = (k*M) * |L a i| + k * bad i := by ring
    simp_rw [heq, hazard_expect_affine _ _ hs ht (hsAbs i)]
    ring
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hE i)
  have hcount : (∑ i, bad i) =
      B'^2 * (Finset.univ.filter fun i => e < |b i|).card := by
    unfold bad
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hcount] at hsum
  unfold hazardResidualMean hazardResidualSlack
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact hsum.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hAbsTotal hM) le_rfl) hk)

end PiClose
