module

public import IndexGateImage
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass
open scoped BigOperators
namespace FibFrame.Gates
open Packed FibonacciSpacing

theorem indexPoly_det {R K : Type*} [CommRing R] [Field K] (f : R →+* K)
    (hf : Function.Injective f) (G P : R[X]) (hg : G.Monic)
    (hs : (G.map f).Separable) (hSplit : (G.map f).Splits) :
    (quotientMulMatrix G P hg).det = resultant G P := by
  classical
  let s := (G.map f).roots.toFinset
  have hs₀ : (G.map f).roots.Nodup := nodup_roots hs
  have hc : s.card = G.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hs₀,← hSplit.natDegree_eq_card_roots,
      natDegree_map_eq_of_injective hf]
  let e := (s.equivFinOfCardEq hc).symm
  let x : Fin G.natDegree → K := fun i => (e i).val
  have hx : Function.Injective x := Subtype.val_injective.comp e.injective
  have hr (i) : G.eval₂ f (x i) = 0 := by
    rw [eval₂_eq_eval_map]
    apply (mem_roots (hg.map f).ne_zero).mp
    exact Multiset.mem_toFinset.mp (e i).property
  have he : (G.map f).roots = Finset.univ.val.map x := by
    apply (Multiset.Nodup.ext hs₀ (Multiset.Nodup.map hx Finset.univ.nodup)).mpr
    intro y
    simp only [Multiset.mem_map,Finset.mem_val,Finset.mem_univ,true_and]
    constructor
    · intro hy
      let z : s := ⟨y,Multiset.mem_toFinset.mpr hy⟩
      exact ⟨e.symm z, congrArg Subtype.val (e.apply_symm_apply z)⟩
    · rintro ⟨i,rfl⟩
      exact Multiset.mem_toFinset.mp (e i).property
  exact quotientMulMatrix_det_resultant G P hg f hf x hx hr hSplit he

variable {N : ℕ}

theorem indexGate_resultant (b : Fin N → Mode × ℕ) (i : Fin N) :
    (quotientMulMatrix (indexGate (b i)) (indexPrior b i) (monic (b i).1 (b i).2)).det =
    resultant (indexGate (b i)) (indexPrior b i) := by
  let f := (algebraMap GoldenField (AlgebraicClosure GoldenField)).comp goldenOrderIncl
  have hf : Function.Injective f := (algebraMap GoldenField
    (AlgebraicClosure GoldenField)).injective.comp incl_injective
  apply indexPoly_det f hf
  · change (Polynomial.map ((algebraMap GoldenField (AlgebraicClosure GoldenField)).comp goldenOrderIncl) _).Separable
    rw [← Polynomial.map_map]
    exact (G_separable (b i).1 (b i).2).map
  · exact IsAlgClosed.splits _

theorem indexPrior_coprime {b : Fin N → Mode × ℕ} (hb : Function.Injective b)
    (hr : ∀ i, allowed (b i).1 (b i).2) (i : Fin N) :
    IsCoprime (inclPoly (indexGate (b i))) (inclPoly (indexPrior b i)) := by
  unfold indexPrior
  rw [map_prod]
  apply IsCoprime.prod_right
  intro j hj
  exact gate_coprime (hr i) (hr j) (by
    by_contra! h
    have hh := hb (Prod.ext h.1 h.2)
    exact (Finset.mem_filter.mp hj).2.1.ne hh.symm)

theorem indexGate_det_ne {b : Fin N → Mode × ℕ} (hb : Function.Injective b)
    (hr : ∀ i, allowed (b i).1 (b i).2) (i : Fin N) :
    (quotientMulMatrix (indexGate (b i)) (indexPrior b i) (monic (b i).1 (b i).2)).det ≠ 0 := by
  rw [indexGate_resultant]
  intro hz
  have h := indexPrior_coprime hb hr i
  have hc := resultant_ne_zero _ _ h
  change resultant ((indexGate (b i)).map goldenOrderIncl)
    ((indexPrior b i).map goldenOrderIncl) ≠ 0 at hc
  rw [resultant_map_map,natDegree_map_eq_of_injective incl_injective (p := indexGate (b i)),
    natDegree_map_eq_of_injective incl_injective (p := indexPrior b i),hz,map_zero] at hc
  exact hc rfl

end FibFrame.Gates
