module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public section

/-! Vandermonde divisibility for arbitrary polynomial evaluation minors. -/

namespace LambertGap
open scoped BigOperators
open Polynomial

/-- Polynomial evaluation matrices factor through the ordinary Vandermonde
matrix, with no bound on the original column degrees. -/
theorem eval_matrix_factors_vandermonde {R κ : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} (v : Fin n → R) (p : κ → R[X]) :
    ∃ c : Matrix (Fin n) κ R,
      (fun i j => (p j).eval (v i)) = Matrix.vandermonde v * c := by
  classical
  by_cases hn : n = 0
  · subst n
    exact ⟨0, by ext i; exact Fin.elim0 i⟩
  let q : R[X] := ∏ i : Fin n, (X - C (v i))
  have hq : q.Monic := by
    simpa [q] using monic_prod_X_sub_C v Finset.univ
  have hdeg : q.natDegree = n := by simp [q]
  have hq1 : q ≠ 1 := by
    intro h
    have := congrArg Polynomial.natDegree h
    simp [hdeg] at this
    exact hn this
  refine ⟨fun k j => (p j %ₘ q).coeff k, ?_⟩
  ext i j
  have hz : q.eval (v i) = 0 := by
    simp only [q, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have he : (p j %ₘ q).eval (v i) = (p j).eval (v i) :=
    eval₂_modByMonic_eq_self_of_root hz
  rw [← he, eval_eq_sum_range' (hdeg ▸ natDegree_modByMonic_lt (p j) hq hq1)]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

/-- Two separately evaluated row families retain the product of their
Vandermonde divisors. This is the algebraic fixed-row-partition saving. -/
theorem two_vandermonde_dvd_eval_det {R : Type*} [CommRing R] [Nontrivial R]
    {a b : ℕ} (v : Fin a → R) (w : Fin b → R)
    (p q : Fin a ⊕ Fin b → R[X]) :
    (Matrix.vandermonde v).det * (Matrix.vandermonde w).det ∣
      (Matrix.fromRows (fun i j => (p j).eval (v i))
        (fun i j => (q j).eval (w i))).det := by
  classical
  obtain ⟨c, hc⟩ := eval_matrix_factors_vandermonde v p
  obtain ⟨d, hd⟩ := eval_matrix_factors_vandermonde w q
  have hf : Matrix.fromRows (fun i j => (p j).eval (v i))
      (fun i j => (q j).eval (w i)) =
      Matrix.fromBlocks (Matrix.vandermonde v) 0 0 (Matrix.vandermonde w) *
        Matrix.fromRows c d := by
    rw [Matrix.fromBlocks_mul_fromRows]
    simp only [Matrix.zero_mul, add_zero, zero_add]
    rw [← hc, ← hd]
  rw [hf, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁]
  exact dvd_mul_right _ _

/-- The two-family divisor survives arbitrary row coefficients. -/
theorem two_vandermonde_dvd_scaled_eval_det {R : Type*} [CommRing R] [Nontrivial R]
    {a b : ℕ} (v : Fin a → R) (w : Fin b → R)
    (p q : Fin a ⊕ Fin b → R[X]) (scale : Fin a ⊕ Fin b → R) :
    (Matrix.vandermonde v).det * (Matrix.vandermonde w).det ∣
      Matrix.det (fun i j => scale i *
        Matrix.fromRows (fun k l => (p l).eval (v k))
          (fun k l => (q l).eval (w k)) i j) := by
  erw [Matrix.det_mul_column scale
    (Matrix.fromRows (fun k l => (p l).eval (v k)) (fun k l => (q l).eval (w k)))]
  exact dvd_mul_of_dvd_right (two_vandermonde_dvd_eval_det v w p q) _

/-- Arbitrary polynomial columns retain the full Vandermonde divisor, even when
the nodes are not distinct. -/
theorem vandermonde_dvd_eval_det {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} (v : Fin n → R) (p : Fin n → R[X]) :
    (Matrix.vandermonde v).det ∣ Matrix.det (fun i j : Fin n => (p j).eval (v i)) := by
  obtain ⟨c, hc⟩ := eval_matrix_factors_vandermonde v p
  rw [hc, Matrix.det_mul]
  exact dvd_mul_right _ _

/-- The divisor applies in particular to every square monomial minor. -/
theorem vandermonde_dvd_monomial_det {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} (v : Fin n → R) (exponent : Fin n → ℕ) :
    (Matrix.vandermonde v).det ∣
      Matrix.det (fun i j : Fin n => v i ^ exponent j) := by
  simpa using vandermonde_dvd_eval_det v (fun j => (X : R[X]) ^ exponent j)

/-- Negative column exponents are allowed when the nodes are units. -/
theorem vandermonde_dvd_integer_monomial_det {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} (v : Fin n → Rˣ) (exponent : Fin n → ℤ) :
    (Matrix.vandermonde (fun i => (v i : R))).det ∣
      Matrix.det (fun i j : Fin n => ((v i ^ exponent j : Rˣ) : R)) := by
  classical
  obtain ⟨m, hm⟩ := Finite.exists_ge exponent
  let k : Fin n → ℕ := fun j => (exponent j - m).toNat
  have hk (j) : (k j : ℤ) = exponent j - m :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hm j))
  have hfac : (fun i j : Fin n => ((v i ^ exponent j : Rˣ) : R)) =
      Matrix.of (fun i j => ((v i ^ m : Rˣ) : R) * (v i : R) ^ k j) := by
    funext i j
    have he : exponent j = m + (k j : ℤ) := by rw [hk]; abel
    rw [he, zpow_add]
    simp
  rw [hfac, Matrix.det_mul_column (fun i => ((v i ^ m : Rˣ) : R))
    (fun i j => (v i : R) ^ k j)]
  exact dvd_mul_of_dvd_right (vandermonde_dvd_monomial_det (fun i => (v i : R)) k) _

/-- Pairwise divisibility contributions add in every monomial determinant. -/
theorem pow_dvd_monomial_det {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} (v : Fin n → R) (exponent : Fin n → ℕ) (d : R)
    (weight : Fin n → Fin n → ℕ)
    (h : ∀ i j, i < j → d ^ weight i j ∣ v j - v i) :
    d ^ (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, weight i j) ∣
      Matrix.det (fun i j : Fin n => v i ^ exponent j) := by
  apply dvd_trans _ (vandermonde_dvd_monomial_det v exponent)
  rw [Matrix.det_vandermonde]
  simp only [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  apply Finset.prod_dvd_prod_of_dvd
  intro j hj
  exact h i j (Finset.mem_Ioi.mp hj)

/-- The two polynomial row families contribute their pair gains additively. -/
theorem pow_dvd_two_family_eval_det {R : Type*} [CommRing R] [Nontrivial R]
    {a b : ℕ} (v : Fin a → R) (w : Fin b → R)
    (p q : Fin a ⊕ Fin b → R[X]) (scale : Fin a ⊕ Fin b → R)
    (d : R) (u : Fin a → Fin a → ℕ) (z : Fin b → Fin b → ℕ)
    (hu : ∀ i j, i < j → d ^ u i j ∣ v j - v i)
    (hz : ∀ i j, i < j → d ^ z i j ∣ w j - w i) :
    d ^ ((∑ i : Fin a, ∑ j ∈ Finset.Ioi i, u i j) +
      (∑ i : Fin b, ∑ j ∈ Finset.Ioi i, z i j)) ∣
      Matrix.det (fun i j => scale i *
        Matrix.fromRows (fun k l => (p l).eval (v k))
          (fun k l => (q l).eval (w k)) i j) := by
  apply dvd_trans _ (two_vandermonde_dvd_scaled_eval_det v w p q scale)
  rw [pow_add]
  exact mul_dvd_mul
    (pow_dvd_monomial_det v (fun j => j.val) d u hu)
    (pow_dvd_monomial_det w (fun j => j.val) d z hz)

/-- The weighted divisor also holds for integer column exponents at unit nodes. -/
theorem pow_dvd_integer_monomial_det {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} (v : Fin n → Rˣ) (exponent : Fin n → ℤ) (d : R)
    (weight : Fin n → Fin n → ℕ)
    (h : ∀ i j, i < j → d ^ weight i j ∣ (v j : R) - (v i : R)) :
    d ^ (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, weight i j) ∣
      Matrix.det (fun i j : Fin n => ((v i ^ exponent j : Rˣ) : R)) := by
  apply dvd_trans _ (vandermonde_dvd_integer_monomial_det v exponent)
  rw [Matrix.det_vandermonde]
  simp only [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  apply Finset.prod_dvd_prod_of_dvd
  intro j hj
  exact h i j (Finset.mem_Ioi.mp hj)

/-- Finite signed expansions preserve the sum of the two minor gains.
Coefficients are arbitrary elements of the regular coefficient ring. -/
theorem pow_dvd_sum_two_factors {R ι : Type*} [CommRing R]
    (s : Finset ι) (d : R) (gain : ℕ) (a b c : ι → R)
    (ka kb : ι → ℕ)
    (ha : ∀ t ∈ s, d ^ ka t ∣ a t)
    (hb : ∀ t ∈ s, d ^ kb t ∣ b t)
    (hgain : ∀ t ∈ s, gain ≤ ka t + kb t) :
    d ^ gain ∣ ∑ t ∈ s, c t * (a t * b t) := by
  apply Finset.dvd_sum
  intro t ht
  apply dvd_mul_of_dvd_right
  apply dvd_trans (pow_dvd_pow d (hgain t ht))
  rw [pow_add]
  exact mul_dvd_mul (ha t ht) (hb t ht)

/-- The determinant of two row blocks expands over every row partition. -/
theorem det_add_eq_sum_row_partitions {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι R) :
    (A + B).det = ∑ s : Finset ι, Matrix.det (s.piecewise A B) := by
  exact Matrix.detRowAlternating.toMultilinearMap.map_add_univ A B

/-- A uniform gain in every row partition survives the two-block expansion. -/
theorem pow_dvd_det_add_of_row_partitions {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι R) (d : R) (gain : ℕ)
    (h : ∀ s : Finset ι, d ^ gain ∣ Matrix.det (s.piecewise A B)) :
    d ^ gain ∣ (A + B).det := by
  rw [det_add_eq_sum_row_partitions]
  exact Finset.dvd_sum (fun s _ => h s)

/-- Count congruent pairs in a square minor's row list. -/
def residuePairs {n : ℕ} (row : Fin n → ℕ) (e : ℕ) : ℕ :=
  ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, if row i % e = row j % e then 1 else 0

/-- At an e-th root of unity, every congruent row pair contributes a linear
factor to an arbitrary monomial minor; all contributions hold simultaneously. -/
theorem root_unity_pow_dvd_monomial_minor {K : Type*} [Field K]
    {n : ℕ} (row exponent : Fin n → ℕ) (e : ℕ) (ζ : K) (hζ : ζ ^ e = 1) :
    (X - C ζ) ^ residuePairs row e ∣
      Matrix.det (fun i j : Fin n => (X : K[X]) ^ (row i * exponent j)) := by
  simpa only [residuePairs, ← pow_mul] using
    (pow_dvd_monomial_det (fun i => (X : K[X]) ^ row i) exponent (X - C ζ)
      (fun i j => if row i % e = row j % e then 1 else 0) (by
        intro i j _
        split_ifs with he
        · simp only [pow_one]
          apply dvd_iff_isRoot.mpr
          change ((X ^ row j - X ^ row i : K[X]).eval ζ) = 0
          simp only [eval_sub, eval_pow, eval_X]
          rw [pow_eq_pow_mod (row j) hζ, pow_eq_pow_mod (row i) hζ, he]
          exact sub_self _
        · simp))

/-- Enumerate an arbitrary row partition and its complement together. -/
noncomputable def rowPartitionEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) :
    Fin (Fintype.card {i // i ∈ s}) ⊕ Fin (Fintype.card {i // i ∉ s}) ≃ ι :=
  (Equiv.sumCongr (Fintype.equivFin {i // i ∈ s}).symm
    (Fintype.equivFin {i // i ∉ s}).symm).trans (Equiv.sumCompl (· ∈ s))

/-- Total pair gain within the two parts of an arbitrary row partition. -/
noncomputable def rowPartitionGain {ι : Type*} [Fintype ι] [DecidableEq ι]
    (weight : ι → ι → ℕ) (s : Finset ι) : ℕ :=
  (∑ i : Fin (Fintype.card {i // i ∈ s}), ∑ j ∈ Finset.Ioi i,
    weight (rowPartitionEquiv s (.inl i)) (rowPartitionEquiv s (.inl j))) +
  (∑ i : Fin (Fintype.card {i // i ∉ s}), ∑ j ∈ Finset.Ioi i,
    weight (rowPartitionEquiv s (.inr i)) (rowPartitionEquiv s (.inr j)))

/-- For every row partition, its complete within-part pair gain divides the
actual determinant with the corresponding polynomial family selected in each row. -/
theorem pow_rowPartitionGain_dvd_piecewise_eval_det
    {R ι : Type*} [CommRing R] [Nontrivial R] [Fintype ι] [DecidableEq ι]
    (v : ι → R) (p q : ι → R[X]) (scaleA scaleB : ι → R)
    (d : R) (weight : ι → ι → ℕ)
    (hw : ∀ i j, d ^ weight i j ∣ v j - v i) (s : Finset ι) :
    d ^ rowPartitionGain weight s ∣
      Matrix.det (s.piecewise (fun i j => scaleA i * (p j).eval (v i))
        (fun i j => scaleB i * (q j).eval (v i))) := by
  classical
  let e := rowPartitionEquiv s
  let A : Matrix ι ι R := s.piecewise
    (fun i j => scaleA i * (p j).eval (v i))
    (fun i j => scaleB i * (q j).eval (v i))
  have hl (i : Fin (Fintype.card {i // i ∈ s})) : e (.inl i) ∈ s :=
    ((Fintype.equivFin {i // i ∈ s}).symm i).property
  have hr (i : Fin (Fintype.card {i // i ∉ s})) : e (.inr i) ∉ s :=
    ((Fintype.equivFin {i // i ∉ s}).symm i).property
  let scale := Sum.elim (fun i => scaleA (e (.inl i)))
    (fun i => scaleB (e (.inr i)))
  have hm : A.submatrix e e =
      (fun i j => scale i * Matrix.fromRows
        (fun k l => (p (e l)).eval (v (e (.inl k))))
        (fun k l => (q (e l)).eval (v (e (.inr k)))) i j) := by
    ext i j
    cases i with
    | inl i => simp [A, Matrix.submatrix, Matrix.fromRows, Finset.piecewise, hl i, scale]
    | inr i => simp [A, Matrix.submatrix, Matrix.fromRows, Finset.piecewise, hr i, scale]
  have h := pow_dvd_two_family_eval_det
    (fun i => v (e (.inl i))) (fun i => v (e (.inr i)))
    (fun j => p (e j)) (fun j => q (e j)) scale d
    (fun i j => weight (e (.inl i)) (e (.inl j)))
    (fun i j => weight (e (.inr i)) (e (.inr j)))
    (fun i j _ => hw _ _) (fun i j _ => hw _ _)
  change d ^ rowPartitionGain weight s ∣ A.det
  rw [← Matrix.det_submatrix_equiv_self e A, hm]
  exact h

/-- Finite two-family pole saving. A common lower bound on the pair gains in
every row partition divides the determinant of the sum of the two scaled
polynomial evaluation families. No determinant expansion is assumed. -/
theorem pow_dvd_det_two_polynomial_families
    {R ι : Type*} [CommRing R] [Nontrivial R] [Fintype ι] [DecidableEq ι]
    (v : ι → R) (p q : ι → R[X]) (scaleA scaleB : ι → R)
    (d : R) (weight : ι → ι → ℕ) (gain : ℕ)
    (hw : ∀ i j, d ^ weight i j ∣ v j - v i)
    (hgain : ∀ s : Finset ι, gain ≤ rowPartitionGain weight s) :
    d ^ gain ∣ Matrix.det (fun i j =>
      scaleA i * (p j).eval (v i) + scaleB i * (q j).eval (v i)) := by
  apply pow_dvd_det_add_of_row_partitions
  intro s
  exact dvd_trans (pow_dvd_pow d (hgain s))
    (pow_rowPartitionGain_dvd_piecewise_eval_det v p q scaleA scaleB d weight hw s)

end LambertGap
