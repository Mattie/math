module

public import ProductLast
public import Truncate
public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section

namespace Multiplicity
open PowerSeries
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {r A : ℝ}
  {k : ℕ} {P : Polynomial K}

theorem disk_divide (hr : 0 < r) (hP : Last (P : PowerSeries K) r k)
    (hd : P.natDegree ≤ k) (G : Polynomial K) (hG : Bound (G : PowerSeries K) r A) :
    ∃ Q : Polynomial K, Bound (Q : PowerSeries K) r (A / weight (P : PowerSeries K) r k) ∧
    ∀ i ≥ k, coeff i ((G : PowerSeries K)-(P : PowerSeries K)*(Q : PowerSeries K)) = 0 := by
  have hp : P ≠ 0 := by
    intro h
    have := hP.pos
    simp [weight,h] at this
  let Q := G/P
  have he : (G : PowerSeries K)-(P : PowerSeries K)*(Q : PowerSeries K) = ((G%P:Polynomial K) : PowerSeries K) := by
    have ha := congrArg (fun z : Polynomial K => (z : PowerSeries K)) (EuclideanDomain.div_add_mod G P)
    rw [Polynomial.coe_add,Polynomial.coe_mul] at ha
    exact sub_eq_of_eq_add' ha.symm
  have hz (i : ℕ) (hi : k ≤ i) : coeff i ((G : PowerSeries K)-(P : PowerSeries K)*(Q : PowerSeries K)) = 0 := by
    rw [he, Polynomial.coeff_coe]
    apply Polynomial.coeff_eq_zero_of_degree_lt
    exact (Polynomial.degree_mod_lt G hp).trans_le
      (Polynomial.degree_le_natDegree.trans (by exact_mod_cast hd.trans hi))
  refine ⟨Q,?_,hz⟩
  by_cases hq : (Q : PowerSeries K) = 0
  · intro i
    simpa [weight,hq] using div_nonneg hG.nn hP.pos.le
  obtain ⟨j,hj⟩ := (converges_poly hr Q).exists_last hq hr
  have he' := hz (k+j) (by omega)
  rw [map_sub,sub_eq_zero] at he'
  have h := hG (k+j)
  rw [weight,he',← weight, hP.product_weight hj hr, mul_comm] at h
  exact fun i => (hj.le i).trans ((le_div_iff₀ hP.pos).mpr h)

end Multiplicity
