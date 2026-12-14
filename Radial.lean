module

public import Large

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p n : ℕ} [Fact p.Prime] {r : ℝ}

theorem radial_der (hr : 0 < r) (g : (PadicComplex p)[X]) :
    gn r (derivative g) * r ≤ gn r g := by
  simpa using gn_hasse hr g 1

theorem radial_iter (hr : 0 < r) (g : (PadicComplex p)[X]) (i : ℕ) :
    gn r ((derivative^[i]) g) * r^i ≤ gn r g := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',pow_succ',← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (radial_der hr _) (by positivity)).trans ih

theorem gn_product {ι : Type*} (hr : 0 < r) (s : Finset ι) (F : ι → (PadicComplex p)[X]) :
    gn r (∏ i ∈ s, F i) = ∏ i ∈ s, gn r (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gn_one]
  | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.prod_insert hi,gn_mul hr,ih]

theorem radial_initial (hr : 0 < r) (g : Fin n → (PadicComplex p)[X]) :
    gn r (initial g) * r^tri n ≤ ∏ i, gn r (g i) := by
  rw [ordinary_init,Matrix.det_apply']
  apply gn_sum_weight hr (by positivity) (Finset.prod_nonneg fun i _ => gn_nonneg hr _)
  intro σ _
  have hi (z : ℤ) : gn r (z:(PadicComplex p)[X]) ≤ 1 := by
    rw [← map_intCast (C : PadicComplex p →+* (PadicComplex p)[X]),gn_C]
    exact IsUltrametricDist.norm_intCast_le_one _ _
  have he : tri n = ∑ i, (σ i).val := (Equiv.sum_comp σ Fin.val).symm
  simp only [Matrix.of_apply]
  rw [gn_mul hr,gn_product hr,he,← Finset.prod_pow_eq_pow_sum,mul_assoc,← Finset.prod_mul_distrib]
  apply (mul_le_of_le_one_left _ (hi _)).trans
  · exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg (gn_nonneg hr _) (by positivity))
      fun i _ => radial_iter hr _ _
  exact Finset.prod_nonneg fun i _ => mul_nonneg (gn_nonneg hr _) (by positivity)

theorem gn_shrink (hr : 0 < r) (hr1 : r ≤ 1) (g : (PadicComplex p)[X]) : gn r g ≤ gn 1 g := by
  obtain ⟨i,hi⟩ := g.exists_eq_gaussNorm (NormedField.toAbsoluteValue _) r
  rw [gn,hi]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr.le hr1)).trans (coeff_gn g i)

theorem radial_aug (hr : 0 < r) (hr1 : r ≤ 1) (g : Fin n → (PadicComplex p)[X])
    (f : (PadicComplex p)[X]) (hg : ∀ i, gn 1 (g i) ≤ 1) :
    gn r (initial (appendCol g f)) * r^tri (n+1) ≤ gn r f := by
  apply (radial_initial hr _).trans
  rw [Fin.prod_univ_castSucc,append_high]
  apply mul_le_of_le_one_left (gn_nonneg hr _)
  exact Finset.prod_le_one₀ (fun _ _ => gn_nonneg hr _) fun i _ => by
    rw [append_low];exact (gn_shrink hr hr1 _).trans (hg i)
end Multiplicity
