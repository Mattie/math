module

public import Augment
public import Pair

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p n B : ℕ} [Fact p.Prime]

noncomputable def minor {K : Type*} [Field K] (f : Fin n → K[X]) (J : Fin n → ℕ) :=
  Matrix.det (Matrix.of fun i j => (f j).coeff (J i))

theorem init_expand (f : Fin n → (PadicComplex p)[X]) (hf : ∀ i, (f i).natDegree ≤ B) :
    initial f = ∑ J ∈ Fintype.piFinset (fun _ : Fin n => Finset.range (B+1)),
      (∏ i : Fin n, (derivative^[i.val]) (X^(J i))) * C (minor f J) := by
  let φ := (Matrix.detRowAlternating (n := Fin n) (R := (PadicComplex p)[X])).toMultilinearMap
  let u := fun (i : Fin n) (d : ℕ) (j : Fin n) => (derivative^[i.val]) (X^d) * C ((f j).coeff d)
  have he : Matrix.of (fun i j : Fin n => (derivative^[i.val]) (f j)) =
      Matrix.of (fun i => ∑ d ∈ Finset.range (B+1), u i d) := by
    ext i j : 1
    rw [Matrix.of_apply,Matrix.of_apply,Finset.sum_apply]
    conv_lhs => rw [(f j).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (hf j)),iterate_derivative_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [iterate_derivative_C_mul,mul_comm]
  rw [ordinary_init,he]
  change φ (fun i => ∑ d ∈ Finset.range (B+1), u i d) = _
  rw [φ.map_sum_finset (α := fun _ => ℕ) u]
  apply Finset.sum_congr rfl
  intro J _
  rw [minor,RingHom.map_det]
  exact Matrix.det_mul_column (fun i : Fin n => (derivative^[i.val]) (X^(J i)))
    (C.mapMatrix (Matrix.of fun i j => (f j).coeff (J i)))

theorem der_mono_bound (K : Type*) [NormedField K] [IsUltrametricDist K] (d i : ℕ) :
    gn 1 ((derivative^[i]) ((X:K[X])^d)) ≤ 1 := by
  rw [iterate_derivative_X_pow_eq_C_mul,gn_mul one_pos,gn_C,gn_pow one_pos,gn_X,one_pow,mul_one]
  exact IsUltrametricDist.norm_natCast_le_one _ _

theorem initial_le_minors (f : Fin n → (PadicComplex p)[X]) (hf : ∀ i, (f i).natDegree ≤ B)
    {a : ℝ} (ha : 0 ≤ a) (h : ∀ J : Fin n → ℕ, (∀ i, J i ≤ B) → ‖minor f J‖ ≤ a) :
    gn 1 (initial f) ≤ a := by
  rw [init_expand f hf, ← mul_one (gn _ _)]
  apply gn_sum_weight one_pos zero_le_one ha
  intro J hJ
  rw [mul_one,gn_mul one_pos,gn_C]
  have H (s : Finset (Fin n)) :
      gn 1 (∏ i ∈ s, (derivative^[i.val]) ((X:(PadicComplex p)[X])^(J i))) ≤ 1 := by
    induction s using Finset.induction_on with
    | empty => simp [gn_one]
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,gn_mul one_pos]
      exact (mul_le_of_le_one_left (gn_nonneg one_pos _) (der_mono_bound _ _ _)).trans ih
  exact (mul_le_of_le_one_left (norm_nonneg _) (H _)).trans
    (h J fun i => Nat.le_of_lt_succ (Finset.mem_range.mp (Fintype.mem_piFinset.mp hJ i)))
#print axioms initial_le_minors
end Multiplicity
