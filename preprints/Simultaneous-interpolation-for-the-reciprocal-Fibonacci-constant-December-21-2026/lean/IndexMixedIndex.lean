module

public import IndexMoreTriple
public import IndexEndDef

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass FibonacciSpacing FibonacciSample
open scoped BigOperators
namespace FibonacciSpacing

variable {R S J I : Type*} [CommRing R] [CommRing S] [Fintype J] [Fintype I]

/-- The precision may vary with the root after interpolation in one common ring. -/
theorem indexMore_eval_target (f : R →+* S) (T : I → Type*) [∀ i, CommRing (T i)]
    (g : ∀ i, S →+* T i) (hg : ∀ i, Function.Surjective (g i))
    (B : J → S) (hspan : ∀ s : S, ∃ v : J → R, s = ∑ j, B j * f (v j))
    (G : R[X]) (x : I → S) (hR : ∀ i, G.eval₂ f (x i) = 0)
    (hu : ∀ i j, i ≠ j → IsUnit (x i-x j)) (L : AddSubgroup (AdjoinRoot G))
    (hL : ∀ z ∈ L, ∀ i, g i (AdjoinRoot.lift f (x i) (hR i) z) = 0) :
    (∏ i, Nat.card (T i)) ∣ L.index^Fintype.card J := by
  let ev (i : I) := AdjoinRoot.lift f (x i) (hR i)
  let q : (J → AdjoinRoot G) →+ (∀ i, T i) :=
    { toFun := fun z i => g i (∑ j, B j * ev i (z j))
      map_zero' := by funext i; simp
      map_add' := by intros; funext i; simp [mul_add,Finset.sum_add_distrib] }
  have hq : Function.Surjective q := by
    intro y
    choose y' hy' using fun i => hg i (y i)
    obtain ⟨P,hP⟩ := index_interpolate x hu y'
    obtain ⟨Q,rfl⟩ := index_coeff_span f B hspan P
    refine ⟨fun j => AdjoinRoot.mk G (Q j),?_⟩
    funext i
    change g i (∑ j, B j * ev i (AdjoinRoot.mk G (Q j))) = y i
    rw [← hy' i,← hP i]
    congr 1
    change _ = evalRingHom (x i) (∑ j, C (B j) * map f (Q j))
    rw [map_sum]
    simp only [coe_evalRingHom,ev,AdjoinRoot.lift_mk,eval_mul,eval_C,eval₂_eq_eval_map]
  let L' : AddSubgroup (J → AdjoinRoot G) := AddSubgroup.pi Set.univ (fun _ : J => L)
  have hker : L' ≤ q.ker := by
    intro z hz
    change ∀ j ∈ Set.univ, z j ∈ L at hz
    change q z = 0
    funext i
    change g i (∑ j, B j * ev i (z j)) = 0
    simp only [map_sum,map_mul,ev,hL _ (hz _ (Set.mem_univ _)),mul_zero,Finset.sum_const_zero]
  have hh := AddSubgroup.index_dvd_of_le hker
  rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr hq,AddSubgroup.card_top,Nat.card_pi] at hh
  change _ ∣ (AddSubgroup.pi Set.univ (fun _ : J => L)).index at hh
  rw [AddSubgroup.index_pi,Finset.prod_const,Finset.card_univ] at hh
  simpa only [Nat.card_eq_fintype_card] using hh

end FibonacciSpacing

namespace FibFrame.Gates

variable {N p e d : ℕ}

private theorem indexMore_double_zero {b : Fin N → Cell} {i : Fin N} {j : IndexLabel}
    (x : IndexRootRing p (2*e) d)
    (hx : indexLiftReduce p e d x = (indexRootPoint p e d j.1 j.2 : IndexRootRing p e d))
    (hG : (indexGate (b i)).eval₂ (indexRootReduce p (2*e) d) x = 0)
    (Y : Packed.O[X])
    (hY : Y ∈ (RingHom.ker (indexEval p e d j))^2 ⊔ Ideal.span {indexGate (b i)}) :
    Y.eval₂ (indexRootReduce p (2*e) d) x = 0 := by
  let f := eval₂RingHom (indexRootReduce p (2*e) d) x
  change Y ∈ RingHom.ker f
  apply (show (RingHom.ker (indexEval p e d j))^2 ⊔ Ideal.span {indexGate (b i)} ≤ RingHom.ker f from ?_) hY
  apply sup_le
  · rw [pow_two]
    apply Ideal.mul_le.mpr
    intro U hU V hV
    apply RingHom.mem_ker.mpr
    rw [map_mul]
    apply indexLiftReduce_kernel_mul
    · change indexLiftReduce p e d (U.eval₂ (indexRootReduce p (2*e) d) x) = 0
      rw [indexLiftReduce_eval,hx]
      exact RingHom.mem_ker.mp hU
    · change indexLiftReduce p e d (V.eval₂ (indexRootReduce p (2*e) d) x) = 0
      rw [indexLiftReduce_eval,hx]
      exact RingHom.mem_ker.mp hV
  · rw [Ideal.span_singleton_le_iff_mem]
    exact RingHom.mem_ker.mpr hG

private theorem indexMore_sum_choose {α : Type*} [DecidableEq α] (a b : Finset α) (h : b ⊆ a) (x : ℕ) :
    (∑ i : a, if i.val ∈ b then x else 0) = b.card*x := by
  classical
  let E : b ↪ a :=
    ⟨fun i : b => ⟨i.val,h i.property⟩,fun _ _ he => Subtype.ext (congrArg (fun j : a => j.val) he)⟩
  have hE : (Finset.univ.filter (fun j : a => j.val ∈ b)) = b.attach.map E := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,Finset.mem_attach]
    constructor
    · intro hj
      exact ⟨⟨j.val,hj⟩,Subtype.ext rfl⟩
    · rintro ⟨k,rfl⟩
      exact k.property
  rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,hE,Finset.sum_const,Finset.card_map,Finset.card_attach,nsmul_eq_mul,Nat.cast_id]

theorem indexMixed_charge {b : Fin N → Cell} (hb : Function.Injective b)
    (hr : ∀ i, allowed (b i).1 (b i).2)
    (hs : ∀ i j, i ≤ j → (b i).1.positive = (b j).1.positive →
      height (b i).1 (b i).2 ≤ height (b j).1 (b j).2)
    (h : IndexRootParameters p e d) (i : Fin N) (a c t : Finset IndexLabel)
    (hc : c ⊆ a) (ht : t ⊆ c) (hp : ¬ p ∣ indexParentDegree (b i).1 (b i).2)
    (hA : ∀ j ∈ a, IndexCharged b i p e d j)
    (hC : ∀ j ∈ c, IndexDoubleCharged b i p e d j ∨ IndexEndDoubleCharged b i p e d j)
    (hT : ∀ j ∈ t, IndexTripleCharged b i p e d j)
    (hL : ∀ j ∈ a, ∀ k ∈ a, j ≠ k → indexLabelSeparated d j k) :
    p^(2*e*(a.card+c.card+t.card)) ∣ (indexDivided b i).index := by
  classical
  let L := indexDivided b i
  let G := indexGate (b i)
  let f := indexRootReduce p (2*(2*e)) d
  let K (j : a) := e + (if j.val ∈ c then e else 0) + (if j.val ∈ t then e else 0)
  let T (j : a) := IndexRootRing p (K j) d
  have hK (j : a) : K j ≤ 2*(2*e) := by dsimp [K]; split_ifs <;> omega
  have hKpos (j : a) : 0 < K j := lt_of_lt_of_le h.e_pos (by dsimp [K]; omega)
  let g (j : a) : IndexMoreRing p e d →+* T j := indexMoreReduce p _ _ d (hK j)
  let : Fact (1 < p^(2*(2*e))) := ⟨one_lt_pow₀ h.prime_nat.one_lt (Nat.mul_ne_zero
    (by decide) (Nat.mul_ne_zero (by decide) h.e_pos.ne'))⟩
  let : Nontrivial (ModGolden p (2*(2*e))) := inferInstance
  let : Nonempty (Fin (indexRootDegree d)) := ⟨⟨0,Nat.pos_of_ne_zero (indexRootDegree_ne d)⟩⟩
  have hLift (j : a) : ∃ x : IndexMoreRing p e d,
      indexMoreOne p e d x = (indexRootPoint p e d j.val.1 j.val.2 : IndexRootRing p e d) ∧
      G.eval₂ f x = 0 :=
    indexMore_lift G _ (hA j.val j.property).1
      (indexLift_parent_derivative h (hr i) hp j.val (hA j.val j.property).1)
  choose X hX hR using hLift
  have hU (j k : a) (hne : j ≠ k) : IsUnit (X j-X k) := by
    apply indexMoreOne_unit
    rw [map_sub,hX,hX]
    exact indexRootPoint_separate h _ _ _ _ (hL j.val j.property k.val k.property
      (fun he => hne (Subtype.ext he)))
  let B := indexRadical_basis _ (indexRootCoeff p (2*(2*e)) d) (indexRootDegree_ne d)
  have hspan : ∀ s : IndexMoreRing p e d, ∃ v : Fin (indexRootDegree d) → Packed.O,
      s = ∑ j, B j * f (v j) := indexRadical_span p (2*(2*e)) _ _ (indexRootDegree_ne d)
  have hEval (z : AdjoinRoot G) (hz : z ∈ L) (j : a) :
      g j (AdjoinRoot.lift f (X j) (hR j) z) = 0 := by
    obtain ⟨A,Y,hKer,hY,rfl⟩ := (mem_indexDivided hb hr hs i z).mp hz
    rw [AdjoinRoot.lift_mk]
    have hh (k : ℕ) (hk : k ≤ 2*(2*e))
        (h₀ : indexMoreReduce p (2*(2*e)) k d hk (Y.eval₂ f (X j)) = 0)
        (he : K j = k) : g j (Y.eval₂ f (X j)) = 0 := by
      subst k
      exact h₀
    by_cases hJ : j.val ∈ t
    · apply hh (3*e) (by omega)
      · exact hT _ hJ (X j) (hX j) (hR j) A Y hKer hY
      · simp only [K,hJ,ht hJ,ite_true]; omega
    · by_cases hI : j.val ∈ c
      · apply hh (2*e) (by omega)
        · rw [indexMoreReduce_double]
          rcases hC _ hI with hsym|hlift
          case inr => exact hlift (X j) (hX j) (hR j) A Y hKer hY
          have hx : indexLiftReduce p e d (indexMoreTwo p e d (X j)) =
            (indexRootPoint p e d j.val.1 j.val.2 : IndexRootRing p e d) := by
            rw [← RingHom.comp_apply,← indexMoreOne_eq,hX]
          rw [indexLiftReduce_eval]
          exact indexMore_double_zero _ hx (by
            unfold indexMoreTwo
            rw [← indexLiftReduce_eval]
            change indexLiftReduce p (2*e) d (G.eval₂ f (X j)) = 0
            rw [hR j,map_zero]) Y (hsym A Y hKer hY)
        · simp only [K,hJ,hI,ite_false,ite_true,add_zero]; omega
      · apply hh e (by omega)
        · rw [indexMoreReduce_eval]
          change Y.eval₂ (indexRootReduce p e d) (indexMoreOne p e d (X j)) = 0
          rw [hX]
          exact (hA _ j.property).2 A Y hKer hY
        · simp [K,hJ,hI]
  have hh := indexMore_eval_target f T g (fun j => indexMoreReduce_surjective _ _ _ _ (hK j))
    (fun j => B j) hspan G X hR hU L hEval
  have hCard (j : a) : Nat.card (T j) = p^(2*Fintype.card (Fin (indexRootDegree d))*K j) := by
    let : Fact (1 < p^(K j)) := ⟨one_lt_pow₀ h.prime_nat.one_lt (hKpos j).ne'⟩
    let : Nontrivial (ModGolden p (K j)) := inferInstance
    change Nat.card (IndexRootRing p (K j) d) = _
    rw [indexRadical_card _ _ (indexRootDegree_ne d),indexModGolden_card,Fintype.card_fin,
      ← pow_mul,← pow_mul]
    congr 1
    ring
  simp only [hCard,Finset.prod_pow_eq_pow_sum,← Finset.mul_sum] at hh
  have hSum : (∑ j : a, K j) = e*(a.card+c.card+t.card) := by
    unfold K
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_coe,
      nsmul_eq_mul,Nat.cast_id]
    rw [indexMore_sum_choose a c hc e,indexMore_sum_choose a t (ht.trans hc) e]
    ring
  rw [hSum,show 2*Fintype.card (Fin (indexRootDegree d))*(e*(a.card+c.card+t.card)) =
    (2*e*(a.card+c.card+t.card))*Fintype.card (Fin (indexRootDegree d)) by ring,pow_mul] at hh
  exact (Nat.pow_dvd_pow_iff Fintype.card_ne_zero).mp hh

end FibFrame.Gates
