module

public import RowExpansion
public import JetNorm
public import Minor

@[expose] public section

namespace Multiplicity
open Polynomial
noncomputable section
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {n M : ℕ} {r s B : ℝ}

def MinorBound (r s : ℝ) (F : Fin n → PowerSeries K[X]) (M : ℕ) (B : ℝ) :=
  ∀ J : Fin n → ℕ, (∀ i, J i ≤ M) → gn r (rd F J) * s^(∑ i, J i) ≤ B

theorem gn_prod {ι : Type*} (hr : 0 < r) (t : Finset ι) (u : ι → K[X]) :
    gn r (∏ i ∈ t, u i) = ∏ i ∈ t, gn r (u i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [gn_one]
  | @insert i t hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, gn_mul hr, ih]

theorem MinorBound.unit_mul {F : Fin n → PowerSeries K[X]} (hr : 0 < r) (hs : 0 < s)
    (G : PowerSeries K[X]) (hg : ∀ i, jw r s G i ≤ 1)
    (hB : 0 ≤ B) (hF : MinorBound r s F M B) :
    MinorBound r s (fun j => G * F j) M B := by
  intro J hJ
  rw [rd_mul]
  apply gn_sum_weight hr (pow_nonneg hs.le _) hB
  intro q hq
  have hsum (i : Fin n) : (q i).1 + (q i).2 = J i :=
    Finset.mem_antidiagonal.mp (Fintype.mem_piFinset.mp hq i)
  have e : (∑ i, J i) = (∑ i, (q i).1) + ∑ i, (q i).2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (hsum i).symm
  rw [gn_mul hr, gn_prod hr, e, pow_add, mul_mul_mul_comm,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  have h1 : (∏ i, jw r s G (q i).1) ≤ 1 := by
    apply Finset.prod_le_one₀
    · exact fun i _ => mul_nonneg (gn_nonneg hr _) (pow_nonneg hs.le _)
    · exact fun i _ => hg _
  refine (mul_le_of_le_one_left (mul_nonneg (gn_nonneg hr _) (pow_nonneg hs.le _)) h1).trans ?_
  exact hF (fun i => (q i).2) (fun i => by have := hsum i; have := hJ i; omega)

theorem minor_jet (hr : 0 < r) {g : K[X]} (he : gn r g * s = r)
    (f : Fin n → K[X]) (J : Fin n → ℕ) :
    gn r (rd (fun j => jet g (f j)) J) * s ^ (∑ i, J i) =
      gn r (Matrix.det (Matrix.of fun i j => hasseDeriv (J i) (f j))) * r ^ (∑ i, J i) := by
  let A := Matrix.of fun i j => hasseDeriv (J i) (f j)
  have e : rows (fun j => jet g (f j)) J =
      Matrix.of fun i j => g ^ J i * A i j := by
    ext i j
    simp [rows, jet_coeff, A]
  rw [rd, e, Matrix.det_mul_column (fun i => g ^ J i) A,
    Finset.prod_pow_eq_pow_sum, gn_mul hr, gn_pow hr, mul_comm ((gn r g)^_),
    mul_assoc, ← mul_pow, he]

def tri (n : ℕ) := ∑ i : Fin n, i.val

theorem tri_succ (n : ℕ) : tri (n+1) = tri n + n := by
  simp [tri, Fin.sum_univ_succ, Finset.sum_add_distrib]

end
end Multiplicity
