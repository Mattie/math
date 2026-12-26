import LowerWeights

namespace PiClose

open scoped BigOperators
open OAI.PiExponent

variable {ι η : Type*} [Fintype ι] [DecidableEq ι] [Fintype η]
variable {δ : ι → Type*} [∀ i, Fintype (δ i)]

noncomputable def lowerDenom (L : η → ℕ) (E : η → ℕ) : ℝ :=
  ∏ a, (L a : ℝ) ^ E a

theorem lowerDenom_pos (L E : η → ℕ) (hL : ∀ a, 0 < L a) : 0 < lowerDenom L E := by
  unfold lowerDenom
  exact Finset.prod_pos fun a _ => pow_pos (by exact_mod_cast hL a) _

theorem lowerDenom_add (L E F : η → ℕ) :
    lowerDenom L (fun a => E a + F a) = lowerDenom L E * lowerDenom L F := by
  simp only [lowerDenom, pow_add, Finset.prod_mul_distrib]

omit [DecidableEq ι] in
theorem lowerDenom_sum (L : η → ℕ) (k : ι → η → ℕ) :
    (∏ i, lowerDenom L (k i)) = lowerDenom L (fun a => ∑ i, k i a) := by
  unfold lowerDenom
  rw [Finset.prod_comm]
  simp only [Finset.prod_pow_eq_pow_sum]

theorem lowerDenom_cast (L E : η → ℕ) :
    (lowerDenom L E : ℂ) = ((∏ a, (L a : GaussianInt) ^ E a : GaussianInt) : ℂ) := by
  simp only [lowerDenom, map_prod, map_pow, map_natCast, Complex.ofReal_prod,
    Complex.ofReal_pow, Complex.ofReal_natCast]

theorem lower_log_denom (L E : η → ℕ) (hL : ∀ a, 0 < L a) :
    Real.log (lowerDenom L E) = ∑ a, (E a : ℝ) * Real.log (L a) := by
  rw [lowerDenom, Real.log_prod]
  · simp only [Real.log_pow]
  · intro a _
    exact (pow_pos (show (0 : ℝ) < L a by exact_mod_cast hL a) _).ne'

/-- Row expansions with one denominator budget for the entire determinant. -/
theorem lowerClearedDetExpansion (N : Matrix ι ι ℂ) (g : ℕ)
    (L E : η → ℕ) (hL : ∀ a, 0 < L a)
    (k : ∀ i, δ i → η → ℕ) (e : ∀ i, δ i → ℕ)
    (z : ∀ i, δ i → GaussianInt) (C : ∀ i, δ i → ι → GaussianInt)
    (hN : ∀ i j, N i j = ∑ t, ((g : ℂ) ^ e i t * (z i t : ℂ) /
      (lowerDenom L (k i t) : ℂ)) * (C i t j : ℂ))
    (hE : ∀ f : (∀ i, δ i), Matrix.det (fun i j => C i (f i) j) ≠ 0 →
      ∀ a, (∑ i, k i (f i) a) ≤ E a) :
    (lowerDenom L E : ℂ) * N.det =
      ∑ f : (∀ i, δ i), (g : ℂ) ^ (∑ i, e i (f i)) *
        (((∏ a, (L a : GaussianInt) ^ (E a - ∑ i, k i (f i) a)) *
          (∏ i, z i (f i)) * Matrix.det (fun i j => C i (f i) j) : GaussianInt) : ℂ) := by
  classical
  have hN' : N = fun i j => ∑ t, ((g : ℂ) ^ e i t * (z i t : ℂ) /
      (lowerDenom L (k i t) : ℂ)) * (C i t j : ℂ) := by
    funext i j
    exact hN i j
  rw [hN', MatrixTranslation.det_dependent_row_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  have hdetC : Matrix.det (fun i j => (C i (f i) j : ℂ)) =
      ((Matrix.det (fun i j => C i (f i) j) : GaussianInt) : ℂ) :=
    (RingHom.map_det GaussianInt.toComplex (Matrix.of fun i j => C i (f i) j)).symm
  rw [hdetC]
  by_cases hf : Matrix.det (fun i j => C i (f i) j) = 0
  · simp [hf]
  · let K : η → ℕ := fun a => ∑ i, k i (f i) a
    have hLK : (lowerDenom L K : ℂ) ≠ 0 := by exact_mod_cast (lowerDenom_pos L K hL).ne'
    have hsplit : lowerDenom L E = lowerDenom L K * lowerDenom L (fun a => E a - K a) := by
      rw [← lowerDenom_add]
      congr 1
      funext a
      exact (Nat.add_sub_cancel' (hE f hf a)).symm
    simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      ← map_prod, map_mul]
    rw [← Complex.ofReal_prod, lowerDenom_sum]
    rw [hsplit, Complex.ofReal_mul, ← lowerDenom_cast L (fun a => E a - K a)]
    dsimp [K] at hLK
    field_simp
    ring

theorem lowerClearedLogBound (N : Matrix ι ι ℂ) (g : ℕ) (hg : 1 ≤ g)
    (L E : η → ℕ) (hL : ∀ a, 0 < L a)
    (k : ∀ i, δ i → η → ℕ) (e : ∀ i, δ i → ℕ)
    (z : ∀ i, δ i → GaussianInt) (C : ∀ i, δ i → ι → GaussianInt)
    (hN : ∀ i j, N i j = ∑ t, ((g : ℂ) ^ e i t * (z i t : ℂ) /
      (lowerDenom L (k i t) : ℂ)) * (C i t j : ℂ))
    (hE : ∀ f : (∀ i, δ i), Matrix.det (fun i j => C i (f i) j) ≠ 0 →
      ∀ a, (∑ i, k i (f i) a) ≤ E a)
    (B : ℝ) (hB : ∀ f : (∀ i, δ i), Matrix.det (fun i j => C i (f i) j) ≠ 0 →
      B ≤ ((∑ i, e i (f i) : ℕ) : ℝ) * Real.log g)
    (hdet : N.det ≠ 0) :
    B - Real.log (lowerDenom L E) ≤ Real.log ‖N.det‖ := by
  classical
  let D := lowerDenom L E
  have hD : 0 < D := lowerDenom_pos L E hL
  have hDn : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hdetD : (D : ℂ) * N.det ≠ 0 := mul_ne_zero hDn hdet
  let a (f : ∀ i, δ i) : GaussianInt :=
    (∏ a, (L a : GaussianInt) ^ (E a - ∑ i, k i (f i) a)) *
      (∏ i, z i (f i)) * Matrix.det (fun i j => C i (f i) j)
  have hsum : (D : ℂ) * N.det =
      ∑ f : (∀ i, δ i), (g : ℂ) ^ (∑ i, e i (f i)) * (a f : ℂ) :=
    lowerClearedDetExpansion N g L E hL k e z C hN hE
  let M : Matrix Unit Unit ℂ := fun _ _ => (D : ℂ) * N.det
  have hM : M.det = (D : ℂ) * N.det := Matrix.det_unique _
  -- Use the existing one-row lemma with a numerator that omits the pure determinant.
  let z' (f : ∀ i, δ i) : GaussianInt :=
    (∏ a, (L a : GaussianInt) ^ (E a - ∑ i, k i (f i) a)) * (∏ i, z i (f i))
  have hm := SameBase.le_log_norm_det_of_row_expansion
    (δ := fun _ : Unit => ∀ i, δ i) M g hg B (fun _ f => ∑ i, e i (f i))
    (fun _ f => z' f) (fun _ f _ => Matrix.det (fun i j => C i (f i) j))
    (fun _ _ => by simpa only [M, a, z', map_mul, mul_assoc] using hsum)
    (fun f hf => by
      let P : Matrix Unit Unit GaussianInt := fun i _ => Matrix.det (fun j l => C j (f i j) l)
      change P.det ≠ 0 at hf
      rw [Matrix.det_unique] at hf
      simpa using hB (f ()) hf)
    (hM.trans_ne hdetD)
  rw [hM, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD,
    Real.log_mul hD.ne' (norm_ne_zero_iff.mpr hdet)] at hm
  linarith

end PiClose
