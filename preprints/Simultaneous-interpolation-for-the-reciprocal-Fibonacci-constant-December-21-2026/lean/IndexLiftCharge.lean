module

public import IndexLiftNewton
public import IndexLiftSquare
public import IndexLiftMixed

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass FibonacciSpacing FibonacciSample
open scoped BigOperators
namespace FibFrame.Gates

variable {N : ℕ}

theorem indexDivided_charge_lift {p e d : ℕ} {b : Fin N → Cell} (hb : Function.Injective b)
    (hr : ∀ i, allowed (b i).1 (b i).2)
    (hs : ∀ i j, i ≤ j → (b i).1.positive = (b j).1.positive →
      height (b i).1 (b i).2 ≤ height (b j).1 (b j).2)
    (h : IndexRootParameters p e d) (i : Fin N) (a c : Finset IndexLabel) (hc : c ⊆ a)
    (hp : ¬ p ∣ indexParentDegree (b i).1 (b i).2)
    (hA : ∀ j ∈ a, IndexCharged b i p e d j)
    (hC : ∀ j ∈ c, IndexDoubleCharged b i p e d j)
    (hL : ∀ j ∈ a, ∀ k ∈ a, j ≠ k → indexLabelSeparated d j k) :
    p^(2*e*(a.card+c.card)) ∣ (indexDivided b i).index := by
  classical
  let : Nontrivial (ModGolden p e) := h.nontrivial_base
  let : Fact (1 < p^(2*e)) := ⟨one_lt_pow₀ h.prime_nat.one_lt (Nat.mul_ne_zero (by decide) h.e_pos.ne')⟩
  let : Nontrivial (ModGolden p (2*e)) := inferInstance
  let : Nonempty (Fin (indexRootDegree d)) := ⟨⟨0,Nat.pos_of_ne_zero (indexRootDegree_ne d)⟩⟩
  let G := indexGate (b i)
  let f := indexRootReduce p (2*e) d
  let g := indexLiftReduce p e d
  let D : Finset a := c.attach.map
    ⟨fun j : c => ⟨j.val,hc j.property⟩,fun _ _ he => Subtype.ext (congrArg (fun z : a => z.val) he)⟩
  have hD : D.card = c.card := by simp [D]
  have hDc (j : a) (hj : j ∈ D) : j.val ∈ c := by
    obtain ⟨k,_,hk⟩ := Finset.mem_map.mp hj
    change (⟨k.val,hc k.property⟩ : a) = j at hk
    rw [← hk]
    exact k.property
  have hLift (j : a) : ∃ x : IndexRootRing p (2*e) d,
      g x = (indexRootPoint p e d j.val.1 j.val.2 : IndexRootRing p e d) ∧ G.eval₂ f x = 0 :=
    indexLift_simple G _ (hA j.val j.property).1
      (indexLift_parent_derivative h (hr i) hp j.val (hA j.val j.property).1)
  choose X hX hR using hLift
  have hU (j k : a) (hne : j ≠ k) : IsUnit (X j-X k) := by
    apply indexLiftReduce_unit
    change IsUnit (g (X j-X k))
    rw [map_sub,hX,hX]
    exact indexRootPoint_separate h _ _ _ _ (hL j.val j.property k.val k.property
      (fun he => hne (Subtype.ext he)))
  let B := indexRadical_basis _ (indexRootCoeff p (2*e) d) (indexRootDegree_ne d)
  have hspan : ∀ s : IndexRootRing p (2*e) d,
      ∃ v : Fin (indexRootDegree d) → Packed.O, s = ∑ j, B j * f (v j) :=
    indexRadical_span p (2*e) _ _ (indexRootDegree_ne d)
  have hCompose (j : a) : g.comp (eval₂RingHom f (X j)) = indexEval p e d j.val := by
    ext1
    · ext1 q
      change g ((eval₂RingHom f (X j)) (C q)) = (indexEval p e d j.val) (C q)
      simp [f,g,indexEval]
    · simp [indexEval,hX]
  have hS (z : AdjoinRoot G) (hz : z ∈ indexDivided b i) (j : a) (hj : j ∈ D) :
      AdjoinRoot.lift f (X j) (hR j) z = 0 := by
    obtain ⟨A,Y,hKer,hY,rfl⟩ := (mem_indexDivided hb hr hs i z).mp hz
    rw [AdjoinRoot.lift_mk]
    let ev := eval₂RingHom f (X j)
    change Y ∈ RingHom.ker ev
    apply (show (RingHom.ker (indexEval p e d j.val))^2 ⊔ Ideal.span {G} ≤ RingHom.ker ev from ?_)
      (hC _ (hDc j hj) A Y hKer hY)
    apply sup_le
    · rw [pow_two]
      apply Ideal.mul_le.mpr
      intro U hU V hV
      apply RingHom.mem_ker.mpr
      rw [map_mul]
      apply indexLiftReduce_kernel_mul
      · change (g.comp ev) U = 0
        rw [hCompose]
        exact RingHom.mem_ker.mp hU
      · change (g.comp ev) V = 0
        rw [hCompose]
        exact RingHom.mem_ker.mp hV
    · rw [Ideal.span_singleton_le_iff_mem]
      exact RingHom.mem_ker.mpr (hR j)
  have hT (z : AdjoinRoot G) (hz : z ∈ indexDivided b i) (j : a) :
      g (AdjoinRoot.lift f (X j) (hR j) z) = 0 := by
    obtain ⟨A,Y,hKer,hY,rfl⟩ := (mem_indexDivided hb hr hs i z).mp hz
    rw [AdjoinRoot.lift_mk]
    change (g.comp (eval₂RingHom f (X j))) Y = 0
    rw [hCompose]
    exact (hA j.val j.property).2 A Y hKer hY
  have hh := indexLift_eval_mixed f g (indexLiftReduce_surjective p e d)
    (fun j => B j) hspan G X hR hU D (indexDivided b i) hS hT
  have hCard (k : ℕ) [Nontrivial (ModGolden p k)] :
      Nat.card (IndexRootRing p k d) = p^(2*k*Fintype.card (Fin (indexRootDegree d))) := by
    rw [indexRadical_card _ _ (indexRootDegree_ne d),indexModGolden_card,Fintype.card_fin,
      ← pow_mul,← pow_mul]
    congr 1
    ring
  rw [hCard (2*e),hCard e,hD,Fintype.card_coe,← pow_mul,← pow_mul,← pow_add] at hh
  have hc' := Finset.card_le_card hc
  have hEq : 2*(2*e)*Fintype.card (Fin (indexRootDegree d))*c.card+
      2*e*Fintype.card (Fin (indexRootDegree d))*(a.card-c.card) =
      (2*e*(a.card+c.card))*Fintype.card (Fin (indexRootDegree d)) := by
    have ht : a.card = a.card-c.card+c.card := by omega
    nth_rw 2 [ht]
    ring
  rw [hEq,pow_mul] at hh
  exact (Nat.pow_dvd_pow_iff Fintype.card_ne_zero).mp hh

end FibFrame.Gates
