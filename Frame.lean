module

public import MaximumMinor
public import Mix
public import LastPoly
public import ProductLast
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p n k t : ℕ} [Fact p.Prime] {s : ℝ}

theorem last_constant {f : (PadicComplex p)[X]} {a : PadicComplex p}
    (hs : 0 < s) (ha : a ≠ 0) (h : Last (f : PowerSeries (PadicComplex p)) s k) :
    Last ((C a*f : (PadicComplex p)[X]) : PowerSeries (PadicComplex p)) s k := by
  simpa using (last_pow_C hs ha 0).mul h hs

theorem frame (g : Fin (n+1) → (PadicComplex p)[X]) (f : (PadicComplex p)[X])
    (hs : 0 < s) (ht : ∀ i, (g i).coeff t = 0)
    (hw : Last (initial (appendCol g f) : PowerSeries (PadicComplex p)) s k) :
    ∃ (u : Fin (n+1) → (PadicComplex p)[X]) (J : Fin (n+1) → ℕ), Pivot u J ∧ (∀ i, gn 1 (u i) ≤ 1) ∧
      (∀ i, (u i).coeff t = 0) ∧
      Last (initial (appendCol u f) : PowerSeries (PadicComplex p)) s k := by
  obtain ⟨J,hJ,h⟩ := maximum_minor g f (last_ne_poly hw)
  let M := Matrix.of fun i j => (g j).coeff (J i)
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr hJ
  let u := mix g M⁻¹
  have hp : Pivot u J := by
    rw [Pivot,mix_coeff]
    exact Matrix.mul_nonsing_inv M hM
  have hm : (M⁻¹).det ≠ 0 := by rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv];exact inv_ne_zero hJ
  refine ⟨u,J,hp,fun i => ?_,fun i => ?_,?_⟩
  · apply gn_le_of_coeff
    intro j
    rw [← hp.exchange i j]
    have he := mul_le_mul_of_nonneg_right (h (Function.update J i j)) (norm_nonneg (M⁻¹).det)
    rw [← norm_mul,← norm_mul,← mix_minor,← mix_minor,hp.det,norm_one] at he
    exact he
  · simp [u,mix,lin,finsetSum_coeff,coeff_C_mul,ht]
  have he := mix_init (appendCol g f) (extendLow M⁻¹ (fun _ => 0) 1)
  rw [extend_mix,extend_det,one_mul] at he
  simp only [map_zero,zero_mul,add_zero,map_one,one_mul] at he
  rw [show initial (appendCol u f) = _ from he]
  exact last_constant hs hm hw

theorem vanish (g : Fin n → (PadicComplex p)[X]) (f : (PadicComplex p)[X])
    (ht : f.coeff t = 1)
    (hw : Last (initial (appendCol g f) : PowerSeries (PadicComplex p)) s k) :
    ∃ u : Fin n → (PadicComplex p)[X], (∀ i, (u i).coeff t = 0) ∧
      Last (initial (appendCol u f) : PowerSeries (PadicComplex p)) s k := by
  let c := fun i => -(g i).coeff t
  have he := mix_init (appendCol g f) (extendLow 1 c 1)
  rw [extend_mix,extend_det,Matrix.det_one,one_mul,map_one,one_mul,one_mul] at he
  refine ⟨_,?_,he.symm ▸ hw⟩
  intro i
  simp [mix,lin,Matrix.one_apply,c,coeff_C_mul,ht]
end Multiplicity
