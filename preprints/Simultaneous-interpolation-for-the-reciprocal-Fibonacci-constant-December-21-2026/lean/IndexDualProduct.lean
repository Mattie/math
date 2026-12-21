module

public import IndexDualBinet
public import IndexExtraNormalization

@[expose] public section

noncomputable section
open TrivSqZeroExt
open scoped DualNumber BigOperators
namespace FibFrame

variable {R I : Type*} [CommRing R] [DecidableEq I]

/-- A product with exactly one simple zero has zero constant term and a
unit first-order coefficient. -/
theorem indexDualProduct_simple (F : I → R[ε]) (s : Finset I) (j : I)
    (hj : j ∈ s) (h₀ : fst (F j) = 0) (h₁ : IsUnit (snd (F j)))
    (h : ∀ i ∈ s, i ≠ j → IsUnit (fst (F i))) :
    fst (∏ i ∈ s, F i) = 0 ∧ IsUnit (snd (∏ i ∈ s, F i)) := by
  have hprod : IsUnit (fst (∏ i ∈ s.erase j, F i)) := by
    change IsUnit (indexDualReduction (∏ i ∈ s.erase j, F i))
    rw [map_prod]
    exact IsUnit.prod_iff.mpr (fun i hi => h i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi))
  rw [← Finset.mul_prod_erase _ _ hj, fst_mul, DualNumber.snd_mul, h₀]
  simp only [zero_mul,zero_add]
  exact ⟨trivial,h₁.mul hprod⟩

theorem indexDual_mul_simple (a b : R[ε]) (h₀ : fst a = 0)
    (h₁ : IsUnit (snd a)) (hb : IsUnit (fst b)) :
    fst (a*b) = 0 ∧ IsUnit (snd (a*b)) := by
  rw [fst_mul, DualNumber.snd_mul, h₀]
  simp only [zero_mul,zero_add]
  exact ⟨trivial,h₁.mul hb⟩

theorem indexDual_mul_simple_of_unit (a b : R[ε]) (h₀ : fst a = 0)
    (h₁ : IsUnit (snd a)) (hb : IsUnit b) :
    fst (a*b) = 0 ∧ IsUnit (snd (a*b)) :=
  indexDual_mul_simple a b h₀ h₁ (TrivSqZeroExt.isUnit_iff_isUnit_fst.mp hb)

end FibFrame
