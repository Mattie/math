module

public import Points

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass Finset
open scoped goldenRatio
namespace FibFrame.Gates
open Packed

theorem coeff_mirror (m : Mode) (r : ℕ) :
    conjugate (goldenOrderIncl (coeff m r)) = (goldenOrderIncl (coeff m r))⁻¹ := by
  have ht : conjugate (goldenOrderIncl (rootUnit m)) = (goldenOrderIncl (rootUnit m))⁻¹ := by
    unfold rootUnit
    split
    · exact (show conjugate (goldenOrderIncl t) = (goldenOrderIncl t)⁻¹ by
        rw [incl_t,conj_τ])
    · rw [incl_q,show tau goldenAlpha = τ by rfl,map_inv₀,conj_τ]
  unfold coeff signed
  split <;> simp [ht,inv_pow]

theorem point_reciprocal {b : Cell} (hb : allowed b.1 b.2) (i : Fiber b) :
    eval₂RingHom minusComplex (point b i)⁻¹ (G b.1 b.2) = 0 := by
  have hh := point_eval b i
  change (Polynomial.map goldenOrderIncl (poly b.1 b.2)).eval₂ _ _ = 0 at hh ⊢
  rw [eval₂_map,eval_poly] at hh ⊢
  rw [RingHom.comp_apply,← complex_comp,RingHom.comp_apply,coeff_mirror,
    map_inv₀,← RingHom.comp_apply]
  have hx := point_ne hb i
  have hz : plusOrderComplex (coeff b.1 b.2) ≠ 0 := ((coeff_unit _ _).map _).ne_zero
  split_ifs at hh ⊢
  · rw [show 2 * step b.1 b.2 = step b.1 b.2 * 2 by omega,pow_mul] at hh ⊢
    rw [inv_pow,inv_pow]
    field_simp
    linear_combination hh
  · rw [inv_pow,sub_eq_zero,sub_eq_zero.mp hh]

def placeMap (dual : Bool) : GoldenField →+* ℂ := if dual then minusComplex else plusComplex
def site (dual : Bool) (b : Cell) (i : Fiber b) :=
  if dual then (point b i)⁻¹ else point b i

theorem site_eval (dual : Bool) {b : Cell} (hb : allowed b.1 b.2) (i : Fiber b) :
    eval₂RingHom (placeMap dual) (site dual b i) (G b.1 b.2) = 0 := by
  cases dual
  · exact point_eval _ _
  · exact point_reciprocal hb _

theorem site_injective (dual : Bool) (b : Cell) : Function.Injective (site dual b) := by
  cases dual
  · exact point_inj b
  · exact inv_injective.comp (point_inj b)

theorem site_prod (dual : Bool) {b : Cell} (hb : allowed b.1 b.2) {S : Type*} [CommMonoid S]
    (F : ℂ → S) :
    (((G b.1 b.2).map (placeMap dual)).roots.map F).prod = ∏ i, F (site dual b i) := by
  classical
  let P := (G b.1 b.2).map (placeMap dual)
  have hn : P.roots.Nodup := nodup_roots (G_separable _ _).map
  have he : P.roots.toFinset = univ.image (site dual b) := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset,mem_roots ((G_monic _ _).map _).ne_zero,IsRoot,eval_map]
      exact site_eval _ hb _
    · rw [Multiset.toFinset_card_of_nodup hn,← (IsAlgClosed.splits _).natDegree_eq_card_roots,
        card_image_of_injective _ (site_injective dual b),card_univ,Fintype.card_fin]
      exact (degree_complex b _).le
  change (P.roots.map F).prod = _
  rw [← prod_image (site_injective dual b).injOn,← he]
  change _ = (P.roots.toFinset.val.map F).prod
  rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hn]

theorem site_value (dual : Bool) {b : Cell} (hb : allowed b.1 b.2) (z : ℂ) :
    ((G b.1 b.2).map (placeMap dual)).eval z = ∏ i, (z - site dual b i) := by
  rw [(IsAlgClosed.splits _).eval_eq_prod_roots_of_monic ((G_monic _ _).map _)]
  exact site_prod _ hb (fun x => z - x)

end FibFrame.Gates
