module

public import Approx
public import PolyWr

@[expose] public section

namespace Multiplicity
open Filter PowerSeries
open scoped Topology

variable {p n : ℕ} [Fact p.Prime] {r A : ℝ}

theorem analytic_polynomial_bound (hr : 0 < r)
    (f : Fin n → PowerSeries (PadicComplex p)) (hf : ∀ i, ConvergesOn (f i) r)
    (ha : 0 < A) (hw : Bound (wr f) r A) :
    ∀ᶠ t : ℕ in atTop, gn r (initial (fun i => trunc t (f i))) ≤ A := by
  let F := fun (t : ℕ) (i : Fin n) => (trunc t (f i) : PowerSeries (PadicComplex p))
  have h := Approx.wronskian (U := F) hr (fun i => Approx.truncation (hf i))
  filter_upwards [h.eventually_bound hr ha hw] with t ht
  let P := initial (fun i => trunc t (f i))
  obtain ⟨i, hi⟩ := P.exists_eq_gaussNorm (NormedField.toAbsoluteValue (PadicComplex p)) r
  change gn r P ≤ A
  rw [gn, hi]
  have hwr : (P : PowerSeries (PadicComplex p)) = wr (F t) := initial_wr _
  specialize ht i
  rw [← hwr, weight, Polynomial.coeff_coe] at ht
  exact ht

/-- Theorem 1, equation (2), with the stronger exponent n choose 2 from its proof.
The statement allows arbitrary positive real radii and repeated row indices. -/
theorem taylor_minors (hr : 0 < r)
    (f : Fin n → PowerSeries (PadicComplex p)) (hf : ∀ i, ConvergesOn (f i) r)
    (hw : Bound (wr f) r A) (J : Fin n → ℕ) (M : ℕ) (hJ : ∀ i, J i ≤ M) :
    ‖rd f J‖ * r^(∑ i, J i) ≤ (((M:ℝ)+1)*r)^tri n * A := by
  have H (B : ℝ) (hb : A < B) : ‖rd f J‖ * r^(∑ i, J i) ≤ (((M:ℝ)+1)*r)^tri n * B := by
    obtain ⟨t,ht,hM⟩ := ((analytic_polynomial_bound hr f hf (hw.nn.trans_lt hb)
      (hw.mono hb.le)).and (eventually_gt_atTop M)).exists
    have h := polynomial_minor hr (fun i => trunc t (f i)) J M hJ
    have e : (Matrix.of fun i j => (trunc t (f j)).coeff (J i)) = rows f J := by
      ext i j
      simp [rows, coeff_trunc, (hJ i).trans_lt hM]
    rw [e] at h
    exact h.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  have hlim : Tendsto (fun x : ℝ => (((M:ℝ)+1)*r)^tri n * x) (𝓝[>] A)
      (𝓝 ((((M:ℝ)+1)*r)^tri n * A)) := (continuous_const.mul continuous_id).continuousWithinAt
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono H)

#print axioms taylor_minors
end Multiplicity
