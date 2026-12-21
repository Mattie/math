module

public import IndexEvalCharge

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial
open scoped BigOperators
namespace FibonacciSpacing

variable {R S T J I : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Fintype J] [Fintype I]

/-- Evaluate at all roots after extending coefficients, and reduce the
coordinates outside the distinguished subset. -/
theorem indexLift_eval_mixed (f : R →+* S) (g : S →+* T) (hg : Function.Surjective g)
    (C₀ : J → S) (hspan : ∀ s : S, ∃ v : J → R, s = ∑ j, C₀ j * f (v j))
    (G : R[X]) (x : I → S) (hR : ∀ i, G.eval₂ f (x i) = 0)
    (hu : ∀ i j, i ≠ j → IsUnit (x i-x j)) (D : Finset I)
    (L : AddSubgroup (AdjoinRoot G))
    (hS : ∀ z ∈ L, ∀ i ∈ D, AdjoinRoot.lift f (x i) (hR i) z = 0)
    (hT : ∀ z ∈ L, ∀ i, g (AdjoinRoot.lift f (x i) (hR i) z) = 0) :
    Nat.card S^D.card * Nat.card T^(Fintype.card I-D.card) ∣ L.index^Fintype.card J := by
  classical
  let E := Finset.univ \ D
  let ev (i : I) := AdjoinRoot.lift f (x i) (hR i)
  let q : (J → AdjoinRoot G) →+ (I → S) :=
    { toFun := fun z i => ∑ j, C₀ j * ev i (z j)
      map_zero' := by funext i; simp
      map_add' := by intros; funext i; simp [mul_add,Finset.sum_add_distrib] }
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨P,hP⟩ := index_interpolate x hu y
    obtain ⟨Q,rfl⟩ := index_coeff_span f C₀ hspan P
    refine ⟨fun j => AdjoinRoot.mk G (Q j),?_⟩
    funext i
    change ∑ j, C₀ j * ev i (AdjoinRoot.mk G (Q j)) = y i
    rw [← hP i]
    change _ = evalRingHom (x i) (∑ j, C (C₀ j) * map f (Q j))
    rw [map_sum]
    simp only [coe_evalRingHom,ev,AdjoinRoot.lift_mk,eval_mul,eval_C,eval₂_eq_eval_map]
  let r : (I → S) →+ ((D → S) × (E → T)) :=
    { toFun := fun z => (fun i => z i.val,fun i => g (z i.val))
      map_zero' := by apply Prod.ext <;> funext i <;> simp
      map_add' := by intros; ext <;> simp }
  have hr : Function.Surjective r := by
    intro ⟨u,v⟩
    choose v' hv' using fun i : E => hg (v i)
    refine ⟨fun i => if hi : i ∈ D then u ⟨i,hi⟩
      else v' ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩⟩,?_⟩
    change (_,_) = (u,v)
    congr 1
    · funext i
      exact dite_eq_left i.property
    · funext i
      have hi := (Finset.mem_sdiff.mp i.property).2
      simpa [hi] using hv' i
  let L' : AddSubgroup (J → AdjoinRoot G) := AddSubgroup.pi Set.univ (fun _ : J => L)
  have hker : L' ≤ (r.comp q).ker := by
    intro z hz
    change ∀ j ∈ Set.univ, z j ∈ L at hz
    change r (q z) = (0,0)
    apply Prod.ext <;> funext i
    · change (∑ j, C₀ j * ev i.val (z j)) = 0
      simp only [ev,hS _ (hz _ (Set.mem_univ _)) _ i.property,mul_zero,Finset.sum_const_zero]
    · change g (∑ j, C₀ j * ev i.val (z j)) = 0
      simp only [map_sum,map_mul,ev,hT _ (hz _ (Set.mem_univ _)),mul_zero,Finset.sum_const_zero]
  have hh := AddSubgroup.index_dvd_of_le hker
  have hSurj : Function.Surjective (r.comp q) := hr.comp hq
  rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr hSurj,AddSubgroup.card_top,
    Nat.card_prod,Nat.card_fun,Nat.card_fun] at hh
  change _ ∣ (AddSubgroup.pi Set.univ (fun _ : J => L)).index at hh
  rw [AddSubgroup.index_pi,Finset.prod_const,Finset.card_univ] at hh
  unfold E at hh
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_sdiff_of_subset (Finset.subset_univ D),Finset.card_univ] using hh

end FibonacciSpacing
