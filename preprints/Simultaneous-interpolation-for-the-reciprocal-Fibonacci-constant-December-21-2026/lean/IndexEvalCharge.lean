module

public import IndexDescent
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.Eval.Coeff

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial
open scoped BigOperators
namespace FibonacciSpacing

variable {R S I J : Type*} [CommRing R] [CommRing S] [Fintype I] [Fintype J]

/-- Unit differences allow interpolation over a ring with zero divisors. -/
theorem index_interpolate (x : I → S) (hu : ∀ i j, i ≠ j → IsUnit (x i - x j))
    (a : I → S) : ∃ P : S[X], ∀ i, P.eval (x i) = a i := by
  classical
  let T (i : I) : S[X] := ∏ j ∈ Finset.univ.erase i, (X-C (x j))
  have hT₀ (i : I) : IsUnit ((T i).eval (x i)) := by
    unfold T
    rw [eval_prod]
    apply IsUnit.prod_iff.mpr
    intro j hj
    simpa only [eval_sub,eval_X,eval_C] using hu i j
      ((Finset.mem_erase.mp hj).1.symm)
  have hT (i j : I) (hne : j ≠ i) : (T i).eval (x j) = 0 := by
    unfold T
    rw [eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
    simp
  choose d hd using hT₀
  let B (i : I) : S[X] := C (a i * ↑(d i)⁻¹) * T i
  have hB (i j : I) (hne : i ≠ j) : (B i).eval (x j) = 0 := by
    simp [B,hT i j hne.symm]
  refine ⟨∑ i, B i, fun i => ?_⟩
  change evalRingHom (x i) (∑ i, B i) = _
  rw [map_sum,Finset.sum_eq_single i]
  · simp only [coe_evalRingHom,B,eval_mul,eval_C,← hd, mul_assoc, Units.inv_mul, mul_one]
  · intro j _ hji
    exact hB j i hji
  · simp

theorem index_coeff_span (f : R →+* S) (b : J → S)
    (hb : ∀ s : S, ∃ v : J → R, s = ∑ j, b j * f (v j)) (P : S[X]) :
    ∃ Q : J → R[X], P = ∑ j, C (b j) * (Q j).map f := by
  induction P using Polynomial.induction_on' with
  | add F G hF hG =>
    obtain ⟨F',rfl⟩ := hF
    obtain ⟨G',rfl⟩ := hG
    refine ⟨fun j => F' j + G' j,?_⟩
    simp only [Polynomial.map_add,mul_add,Finset.sum_add_distrib]
  | monomial n c =>
    obtain ⟨v,hv⟩ := hb c
    refine ⟨fun j => monomial n (v j),?_⟩
    simp only [Polynomial.map_monomial,C_mul_monomial,← map_sum]
    exact congrArg (monomial n) hv

/-- Evaluate independently at distinct simple roots after a coefficient
extension. The number of generators bounds the cost of this extension. -/
theorem index_eval_charges (f : R →+* S) (b : J → S)
    (hb : ∀ s : S, ∃ v : J → R, s = ∑ j, b j * f (v j))
    (G : R[X]) (x : I → S) (hR : ∀ i, G.eval₂ f (x i) = 0)
    (hu : ∀ i j, i ≠ j → IsUnit (x i - x j))
    (L : AddSubgroup (AdjoinRoot G))
    (hL : ∀ z ∈ L, ∀ i, AdjoinRoot.lift f (x i) (hR i) z = 0) :
    Nat.card S ^ Fintype.card I ∣ L.index ^ Fintype.card J := by
  let ev (i : I) := AdjoinRoot.lift f (x i) (hR i)
  let q : (J → AdjoinRoot G) →+ (I → S) :=
    { toFun := fun z i => ∑ j, b j * ev i (z j)
      map_zero' := by funext i; simp
      map_add' := by intros; funext i; simp [mul_add,Finset.sum_add_distrib] }
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨P,hP⟩ := index_interpolate x hu y
    obtain ⟨Q,rfl⟩ := index_coeff_span f b hb P
    refine ⟨fun j => AdjoinRoot.mk G (Q j),?_⟩
    funext i
    change ∑ j, b j * ev i (AdjoinRoot.mk G (Q j)) = y i
    rw [← hP i]
    change _ = evalRingHom (x i) (∑ j, C (b j) * map f (Q j))
    rw [map_sum]
    simp only [coe_evalRingHom,ev,AdjoinRoot.lift_mk,eval_mul,eval_C,eval₂_eq_eval_map]
  let L' : AddSubgroup (J → AdjoinRoot G) := AddSubgroup.pi Set.univ (fun _ : J => L)
  have hker : L' ≤ q.ker := by
    intro z hz
    change ∀ j ∈ Set.univ, z j ∈ L at hz
    change q z = 0
    funext i
    change ∑ j, b j * ev i (z j) = 0
    simp only [ev,hL _ (hz _ (Set.mem_univ _)),mul_zero,Finset.sum_const_zero]
  have hh := AddSubgroup.index_dvd_of_le hker
  rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr hq,AddSubgroup.card_top,Nat.card_fun] at hh
  change _ ∣ (AddSubgroup.pi Set.univ (fun _ : J => L)).index at hh
  rw [AddSubgroup.index_pi,Finset.prod_const,Finset.card_univ] at hh
  simpa only [Nat.card_eq_fintype_card] using hh

theorem index_eval_charges_descend [Nonempty J] (f : R →+* S) (b : J → S)
    (hb : ∀ s : S, ∃ v : J → R, s = ∑ j, b j * f (v j))
    (G : R[X]) (x : I → S) (hR : ∀ i, G.eval₂ f (x i) = 0)
    (hu : ∀ i j, i ≠ j → IsUnit (x i - x j)) (L : AddSubgroup (AdjoinRoot G))
    (hL : ∀ z ∈ L, ∀ i, AdjoinRoot.lift f (x i) (hR i) z = 0)
    (m k : ℕ) (hCard : Nat.card S = m^(k*Fintype.card J)) :
    m^(k*Fintype.card I) ∣ L.index := by
  have h := index_eval_charges f b hb G x hR hu L hL
  rw [hCard,← pow_mul,show k * Fintype.card J * Fintype.card I =
    (k * Fintype.card I) * Fintype.card J by ring, pow_mul] at h
  exact (Nat.pow_dvd_pow_iff Fintype.card_ne_zero).mp h

end FibonacciSpacing
