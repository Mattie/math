module

public import IndexGateIndex
public import IndexRootPair

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass FibonacciSpacing
open scoped BigOperators
namespace FibFrame.Gates

abbrev IndexLabel := ℤ × Bool

def indexEval (p e d : ℕ) (a : IndexLabel) : Packed.O[X] →+* IndexRootRing p e d :=
  eval₂RingHom (indexRootReduce p e d) (indexRootPoint p e d a.1 a.2)

def indexLabelSeparated (d : ℕ) (a b : IndexLabel) : Prop :=
  ¬ (2*(d:ℤ)) ∣ (a.1-b.1) ∨ a.1 = b.1 ∧ a.2 ≠ b.2

variable {N : ℕ}

def IndexCharged (b : Fin N → Cell) (i : Fin N) (p e d : ℕ) (a : IndexLabel) : Prop :=
  indexEval p e d a (indexGate (b i)) = 0 ∧
    ∀ (A : Packed.O[X] × Packed.O[X]) (Y : Packed.O[X]),
      (∀ j : Fin N, j < i → indexOutput b A j = 0) →
      indexPrior b i * Y = indexOut (b i) A →
      indexEval p e d a Y = 0

theorem indexDivided_charge {p e d : ℕ} {b : Fin N → Cell} (hb : Function.Injective b)
    (hr : ∀ i, allowed (b i).1 (b i).2)
    (hs : ∀ i j, i ≤ j → (b i).1.positive = (b j).1.positive →
      height (b i).1 (b i).2 ≤ height (b j).1 (b j).2)
    (h : IndexRootParameters p e d) (i : Fin N) (a : Finset IndexLabel)
    (hA : ∀ j ∈ a, IndexCharged b i p e d j)
    (hL : ∀ j ∈ a, ∀ k ∈ a, j ≠ k → indexLabelSeparated d j k) :
    p^(2*e*a.card) ∣ (indexDivided b i).index := by
  let := h.nontrivial_base
  let : Nonempty (Fin (indexRootDegree d)) :=
    ⟨⟨0,Nat.pos_of_ne_zero (indexRootDegree_ne d)⟩⟩
  let X : ↥a → IndexRootRing p e d := fun j => indexRootPoint p e d j.val.1 j.val.2
  let f := indexRootReduce p e d
  let C := indexRadical_basis _ (indexRootCoeff p e d) (indexRootDegree_ne d)
  have hspan : ∀ s : IndexRootRing p e d, ∃ v : Fin (indexRootDegree d) → Packed.O,
      s = ∑ j, C j * f (v j) := indexRadical_span p e _ _ (indexRootDegree_ne d)
  have hR (j : (a : Type)) : (indexGate (b i)).eval₂ f (X j) = 0 := (hA j.val j.property).1
  have hUnit (j k : (a : Type)) (hne : j ≠ k) : IsUnit (X j-X k) :=
    indexRootPoint_separate h _ _ _ _ (hL j.val j.property k.val k.property
      (fun h => hne (Subtype.ext h)))
  have hCard : Nat.card (IndexRootRing p e d) = (p^e)^(2 * Fintype.card (Fin (indexRootDegree d))) := by
    rw [indexRadical_card _ _ (indexRootDegree_ne d),indexModGolden_card,Fintype.card_fin,pow_mul]
  have hEval (z : AdjoinRoot (indexGate (b i))) (hz : z ∈ indexDivided b i) (j : (a : Type)) :
      AdjoinRoot.lift f (X j) (hR j) z = 0 := by
    obtain ⟨A,Y,hKer,hY,rfl⟩ := (mem_indexDivided hb hr hs i z).mp hz
    rw [AdjoinRoot.lift_mk]
    exact (hA j.val j.property).2 A Y hKer hY
  have hh := index_eval_charges_descend f (fun j => C j) hspan (indexGate (b i))
    X hR hUnit (indexDivided b i) hEval (p^e) 2 hCard
  rwa [Fintype.card_coe,← pow_mul,show e*(2*a.card)=2*e*a.card by ring] at hh

theorem indexCells_prime_charges (n : ℕ) (L : AddSubgroup
    ((b : (cells n : Type)) → AdjoinRoot (indexGate b.val)))
    (hL : ∀ y ∈ L, ∃ A : Packed.O[X] × Packed.O[X],
      y = fun b => AdjoinRoot.mk _ (indexOut b.val A))
    (P : Finset ℕ) (d e : ℕ → ℕ)
    (hP : ∀ p ∈ P, IndexRootParameters p (e p) (d p))
    (a : ℕ → Fin (Fintype.card (cells n : Type)) → Finset IndexLabel)
    (hA : ∀ p ∈ P, ∀ i, ∀ j ∈ a p i, IndexCharged (indexCells n) i p (e p) (d p) j)
    (hsep : ∀ p ∈ P, ∀ i, ∀ j ∈ a p i, ∀ k ∈ a p i, j ≠ k → indexLabelSeparated (d p) j k) :
    (∏ i, (∏ p ∈ P, p^(2*e p*(a p i).card)) * indexNormResultant (indexCells n) i) ∣ L.index := by
  apply indexCells_dvd n L hL
  intro i
  have hcop (p : ℕ) (hp : p ∈ P) (q : ℕ) (hq : q ∈ P) (hpq : p ≠ q) :
      Nat.Coprime (p^(2*e p*(a p i).card)) (q^(2*e q*(a q i).card)) :=
    ((Nat.coprime_primes (hP p hp).prime_nat (hP q hq).prime_nat).mpr hpq).pow _ _
  have hpow (p : ℕ) (hp : p ∈ P) :
      p^(2*e p*(a p i).card) ∣ (indexDivided (indexCells n) i).index :=
    indexDivided_charge (indexCells_inj n) (indexCells_allowed n) (indexCells_height n)
      (hP p hp) i (a p i) (hA p hp i) (hsep p hp i)
  let V := AdjoinRoot (indexGate (indexCells n i))
  let idV := AddMonoidHom.id V
  have ha : idV.range = ⊤ := AddMonoidHom.range_eq_top.mpr (fun z => ⟨z,rfl⟩)
  have hh := index_multi_charge P _ hcop (indexDivided (indexCells n) i) idV
    (fun _ _ h => h) (by intro z _; exact ⟨z,rfl⟩) (by simpa [idV] using hpow)
  rwa [ha,AddSubgroup.index_top,mul_one] at hh

end FibFrame.Gates
