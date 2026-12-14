module

public import Rank

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p n : ℕ} [Fact p.Prime] {r : ℝ}

theorem ordinary_init (f : Fin n → (PadicComplex p)[X]) :
    initial f = Matrix.det (Matrix.of fun (i j : Fin n) =>
      (derivative^[i.val]) (f j)) := by
  rw [initial, ← Matrix.det_mul_column]
  congr 1
  ext i j : 1
  simp only [Matrix.of_apply, ← factorial_smul_hasseDeriv]
  change (i.val.factorial : (PadicComplex p)[X]) * hasseDeriv i.val (f j) =
    i.val.factorial • hasseDeriv i.val (f j)
  rw [nsmul_eq_mul]

theorem initial_wr (f : Fin n → (PadicComplex p)[X]) :
    (initial f : PowerSeries (PadicComplex p)) = wr (fun i => (f i : PowerSeries _)) := by
  rw [ordinary_init, ← Polynomial.coeToPowerSeries.ringHom_apply, RingHom.map_det, wr]
  have e (m : ℕ) (P : (PadicComplex p)[X]) :
      ((derivative^[m] P) : PowerSeries (PadicComplex p)) =
        ((fun x : PowerSeries (PadicComplex p) => PowerSeries.derivative x)^[m]) P := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      exact (PowerSeries.derivative_coe _).symm
  congr 1
  ext i j : 1
  exact e _ _

theorem polynomial_minor (hr : 0 < r) (f : Fin n → (PadicComplex p)[X])
    (J : Fin n → ℕ) (M : ℕ) (hJ : ∀ i, J i ≤ M) :
    ‖Matrix.det (Matrix.of fun i j => (f j).coeff (J i))‖ * r^(∑ i, J i) ≤
    (((M:ℝ)+1)*r)^tri n * gn r (initial f) := by
  let A := Matrix.of fun i j => hasseDeriv (J i) (f j)
  have h : ‖constantCoeff A.det‖ ≤ gn r A.det := gn_coeff_zero_le hr _
  rw [RingHom.map_det] at h
  have e : constantCoeff.mapMatrix A = Matrix.of fun i j => (f j).coeff (J i) := by
    ext i j
    change (hasseDeriv (J i) (f j)).coeff 0 = _
    simp [hasseDeriv_coeff]
  rw [e] at h
  exact (mul_le_mul_of_nonneg_right h (pow_nonneg hr.le _)).trans (poly_claim hr M f J hJ)

#print axioms initial_wr
#print axioms polynomial_minor
end Multiplicity
