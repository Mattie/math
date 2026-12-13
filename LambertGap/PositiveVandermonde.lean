module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Data.Fin.Rev
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

/-! Generalized Vandermonde matrices on positive real nodes. -/
namespace LambertGap

open Set Matrix
open scoped BigOperators

private theorem coeffs_zero_of_monomial_zeros (n : ℕ) (x : Fin n → ℝ) (e : Fin n → ℕ)
    (hx : StrictMono x) (hx0 : ∀ i, 0 < x i) (he : StrictMono e) (a : Fin n → ℝ)
    (hz : ∀ i, ∑ j, a j * (x i)^(e j) = 0) : ∀ j, a j = 0 := by
  induction n with
  | zero => intro j; exact j.elim0
  | succ n ih =>
    let f := fun y : ℝ => ∑ j : Fin (n+1), a j * y^(e j - e 0)
    have hf (i : Fin (n+1)) : f (x i) = 0 := by
      have hmul : x i ^ (e 0) * f (x i) = 0 := by
        unfold f
        rw [Finset.mul_sum, ← hz i]
        apply Finset.sum_congr rfl
        intro j _
        have hj : e 0 ≤ e j := he.monotone (Fin.zero_le j)
        rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hj]
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ (hx0 i).ne')
    let exp' := fun j : Fin n => e j.succ - e 0 - 1
    let coeff' := fun j : Fin n => a j.succ * (e j.succ - e 0 : ℕ)
    let df := fun y : ℝ => ∑ j : Fin n, coeff' j * y^(exp' j)
    have hDeriv (y : ℝ) : HasDerivAt f (df y) y := by
      have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (n+1))))
        (fun (j : Fin (n+1)) _ => ((hasDerivAt_id y).pow (e j - e 0)).const_mul (a j))
      simpa only [f, df, exp', coeff', Fin.sum_univ_succ, Nat.sub_self, Nat.cast_zero,
        zero_mul, mul_zero, zero_add, mul_one, Pi.pow_apply, id_eq, mul_assoc] using h
    have hrolle (i : Fin n) : ∃ z ∈ Ioo (x i.castSucc) (x i.succ), df z = 0 := by
      exact exists_hasDerivAt_eq_zero (hx Fin.castSucc_lt_succ)
        (fun y _ => (hDeriv y).continuousAt.continuousWithinAt)
        ((hf i.castSucc).trans (hf i.succ).symm) (fun y _ => hDeriv y)
    choose z hzmem hz0 using hrolle
    have hzmono : StrictMono z := by
      intro i j hij
      exact (hzmem i).2.trans_le ((hx.monotone (by
        change i.val + 1 ≤ j.val
        exact Nat.succ_le_of_lt hij)).trans (hzmem j).1.le)
    have he0 (i : Fin n) : e 0 < e i.succ := he (Fin.succ_pos i)
    have hexp : StrictMono exp' := by
      intro i j hij
      have hlt := he (Fin.succ_lt_succ_iff.mpr hij)
      have hi := he0 i
      unfold exp'
      omega
    have hcoeff := ih z exp' hzmono (fun i => (hx0 i.castSucc).trans (hzmem i).1)
      hexp coeff' hz0
    have hsucc (i : Fin n) : a i.succ = 0 :=
      (mul_eq_zero.mp (hcoeff i)).resolve_right (by
        exact_mod_cast (Nat.sub_ne_zero_of_lt (he0 i)))
    have hnz : a 0 = 0 := by
      specialize hf 0
      unfold f at hf
      simp [Fin.sum_univ_succ, hsucc] at hf
      exact hf
    exact Fin.cases hnz hsucc

/-- Distinct positive nodes and distinct natural exponents give an invertible
generalized Vandermonde matrix. -/
theorem det_monomialMatrix_ne_zero {n : ℕ} (x : Fin n → ℝ) (e : Fin n → ℕ)
    (hx : StrictMono x) (hx0 : ∀ i, 0 < x i) (he : StrictMono e) :
    (Matrix.of fun i j => (x i)^(e j)).det ≠ 0 := by
  intro hd
  obtain ⟨a, ha, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  apply ha
  funext j
  apply coeffs_zero_of_monomial_zeros n x e hx hx0 he a _ j
  intro i
  simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, mul_comm] using
    congrFun hz i

/-- The generalized Vandermonde determinant is positive in increasing node
and exponent order. Moving the first node toward zero fixes the sign. -/
theorem det_monomialMatrix_pos {n : ℕ} (x : Fin n → ℝ) (e : Fin n → ℕ)
    (hx : StrictMono x) (hx0 : ∀ i, 0 < x i) (he : StrictMono e) :
    0 < (Matrix.of fun i j => (x i)^(e j)).det := by
  induction n with
  | zero => simp
  | succ n ih =>
    let nodes : ℝ → Fin (n+1) → ℝ := fun y => Fin.cons y (fun i : Fin n => x i.succ)
    let A := fun y : ℝ => Matrix.of (fun i j : Fin (n+1) => (nodes y i)^(e j))
    let c := fun j : Fin (n+1) =>
      (-1 : ℝ)^j.val * (Matrix.of (fun i k : Fin n => (x i.succ)^(e (j.succAbove k)))).det
    let f := fun y : ℝ => ∑ j : Fin (n+1), c j * y^(e j-e 0)
    have hfac (y : ℝ) : (A y).det = y ^ (e 0) * f y := by
      rw [Matrix.det_succ_row_zero, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hle : e 0 ≤ e j := he.monotone (Fin.zero_le j)
      have hpow : y^(e j) = y^(e 0) * y^(e j-e 0) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      have hsub : (A y).submatrix Fin.succ j.succAbove =
          Matrix.of (fun i k : Fin n => (x i.succ)^(e (j.succAbove k))) := by
        ext i k
        simp [A, nodes]
      rw [hsub]
      simp only [A, nodes, c, Matrix.of_apply, Fin.cons_zero, hpow]
      ring
    have h0 : 0 < f 0 := by
      have hne (j : Fin n) : e j.succ - e 0 ≠ 0 :=
        Nat.sub_ne_zero_of_lt (he (Fin.succ_pos j))
      simp only [f, Fin.sum_univ_succ, Nat.sub_self, pow_zero, mul_one, zero_pow (hne _),
        mul_zero, Finset.sum_const_zero, add_zero, c, Fin.val_zero, one_mul, Fin.succAbove_zero]
      exact ih (x ∘ Fin.succ) (e ∘ Fin.succ)
        (fun _ _ h => hx (Fin.succ_lt_succ_iff.mpr h)) (fun i => hx0 i.succ)
        (fun _ _ h => he (Fin.succ_lt_succ_iff.mpr h))
    have hpos : 0 < f (x 0) := by
      by_contra! hle
      have hcont : Continuous f := by unfold f; fun_prop
      obtain ⟨y, hymem, hy0⟩ :=
        intermediate_value_Icc' (hx0 0).le hcont.continuousOn
          (show (0 : ℝ) ∈ Icc (f (x 0)) (f 0) from ⟨hle, h0.le⟩)
      have hy : 0 < y := lt_of_le_of_ne hymem.1 (fun h => h0.ne' (h.symm ▸ hy0))
      have hnodes : StrictMono (nodes y) := by
        intro i j hij
        refine Fin.cases ?_ (fun i' => ?_) j hij
        · intro h
          exact (not_lt_of_ge (Fin.zero_le i) h).elim
        · intro hij
          refine Fin.cases ?_ (fun j' => ?_) i hij
          · intro _
            simpa only [nodes, Fin.cons_zero, Fin.cons_succ] using
              hymem.2.trans_lt (hx (Fin.succ_pos i'))
          · intro h
            simpa only [nodes, Fin.cons_succ] using hx h
      have hnpos (i : Fin (n+1)) : 0 < nodes y i :=
        Fin.cases (by simpa only [nodes, Fin.cons_zero] using hy)
          (fun j => by simpa only [nodes, Fin.cons_succ] using hx0 j.succ) i
      exact (det_monomialMatrix_ne_zero (nodes y) e hnodes hnpos he)
        (by change (A y).det = 0; rw [hfac, hy0, mul_zero])
    have heq : nodes (x 0) = x := by
      funext i
      exact Fin.cases (by simp [nodes]) (fun j => by simp [nodes]) i
    have hp := mul_pos (pow_pos (hx0 0) (e 0)) hpos
    rw [← hfac] at hp
    simpa only [A, heq] using hp

/-- The sign of the geometric power matrix depends only on its size. -/
theorem det_geometricMatrix_signed_pos {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (s t : Fin n → ℕ) (hs : StrictMono s) (ht : StrictMono t) :
    0 < ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : ℝ) *
      (Matrix.of fun i j => q^(s i * t j)).det := by
  let M := Matrix.of fun i j => q^(s i * t j)
  have hmono : StrictMono (fun i => q^(t (Fin.rev i))) := by
    intro i j hij
    exact pow_lt_pow_right_of_lt_one₀ hq0 hq1 (ht (Fin.rev_lt_rev.mpr hij))
  have h := det_monomialMatrix_pos _ _ hmono (fun _ => pow_pos hq0 _) hs
  have he : Matrix.of (fun i j => (q^(t (Fin.rev i)))^(s j)) = (M.submatrix id Fin.revPerm)ᵀ := by
    apply Matrix.ext
    intro i j
    change (q^(t (Fin.rev i)))^(s j) = q^(s j * t (Fin.rev i))
    rw [← pow_mul, Nat.mul_comm]
  rw [he, Matrix.det_transpose, Matrix.det_permute'] at h
  exact h

private theorem reverse_dot_le {n : ℕ} (s t : Fin n → ℕ) (hs : Monotone s) (ht : Monotone t)
    (σ : Equiv.Perm (Fin n)) :
    ∑ j, s (Fin.rev j) * t j ≤ ∑ j, s (σ j) * t j := by
  have ha : Antitone (fun j => s (Fin.rev j)) := fun _ _ h => hs (Fin.rev_le_rev.mpr h)
  have hav := ha.antivary ht
  have h := hav.sum_mul_le_sum_comp_perm_mul (σ := σ.trans Fin.revPerm)
  simpa [Function.comp_def, Fin.revPerm, Fin.rev_rev] using h

/-- The largest permutation monomial in absolute value uses the reversed pairing. -/
theorem abs_det_geometricMatrix_le {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s t : Fin n → ℕ) (hs : Monotone s) (ht : Monotone t) :
    |(Matrix.of fun i j => q^(s i * t j)).det| ≤ (n.factorial : ℝ) *
      q^(∑ j, s (Fin.rev j) * t j) := by
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin n), q^(∑ j, s (Fin.rev j) * t j) := by
      apply Finset.sum_le_sum
      intro σ _
      simp only [Matrix.of_apply, abs_mul, abs_unit_intCast, one_mul,
        Finset.prod_pow_eq_pow_sum, abs_of_nonneg (pow_nonneg hq0 _)]
      let a := ∑ j, s (Fin.rev j) * t j
      let b := ∑ j, s (σ j) * t j
      have h := reverse_dot_le s t hs ht σ
      change q^b ≤ q^a
      have he : b = a + (b-a) := by change a ≤ b at h; omega
      conv_lhs => rw [he, pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hq0 _) (pow_le_one₀ hq0 hq1)
    _ = _ := by
      simp [Finset.sum_const, Fintype.card_perm, nsmul_eq_mul]

end LambertGap
