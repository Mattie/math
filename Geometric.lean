module

public import UnitsDisk
public import Targets

@[expose] public section

namespace Multiplicity
open PowerSeries

variable {K : Type*} [NormedField K]

/-- On the closed disk the analytic function is a polynomial times an
analytic factor with no zeros. Polynomial.roots retains multiplicities. -/
def HasZeros (f : PowerSeries K) (r : ℝ) (k : ℕ) : Prop :=
  ∃ P : Polynomial K, P ≠ 0 ∧ (P.roots.filter fun z => ‖z‖ ≤ r).card = k ∧
    ∃ V : PowerSeries K, ConvergesOn V r ∧ (∀ z : K, ‖z‖ ≤ r → value V z ≠ 0) ∧
      f = (P:PowerSeries K)*V

variable [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
  {r : ℝ} {f : PowerSeries K} {k : ℕ}

theorem HasZeros.last (hr : 0 < r) (h : HasZeros f r k) : Last f r k := by
  obtain ⟨P,hp,hk,V,hv,hz,rfl⟩ := h
  simpa only [hk,add_zero] using (polynomial_roots hr hp).mul (zero_free_last hr hv hz) hr

theorem Last.zeros (hr : 0 < r) (hc : ConvergesOn f r) (hl : Last f r k) : HasZeros f r k := by
  obtain ⟨U,hU,hu,P,hp,he,hk⟩ := prepared_roots hr hc hl
  obtain ⟨V,hV,hv⟩ := disk_inv hr hU hu
  refine ⟨P,hp,hk,V,hV,?_,?_⟩
  · intro z hz h
    have h' := value_mul hU hV hz
    rw [hv,h,mul_zero] at h'
    have h1 : value (1:PowerSeries K) z = 1 := by simpa using value_poly (1:Polynomial K) z
    exact one_ne_zero (h1.symm.trans h')
  rw [← he,mul_assoc,hv,mul_one]

#print axioms HasZeros.last
#print axioms Last.zeros
end Multiplicity
