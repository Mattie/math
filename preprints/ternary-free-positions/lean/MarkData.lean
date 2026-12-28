module

public import Scatter

@[expose] public section

/-! The separation and multiplicity conditions used by the construction. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals
open Erdos406Runs.Witness Erdos406Runs.Restart Finset

abbrev Pair := ℕ × ℕ
abbrev Triple := ℕ × ℕ × ℕ

def span (J n : ℕ) := n+2*J+6
def startAt (G : ℕ) := 100*G+1
def run (G : ℕ) := 300*G+1
def shift (G : ℕ) := 800*G
def layer (G : ℕ) := 3*(shift G+run G)-1

def early (S : Finset ℕ) (G : ℕ) :=
  (trips S).filter fun t => triIndex t < 100*G
def cluster (S : Finset ℕ) (G n : ℕ) :=
  (trips S).filter fun t => 100*G ≤ triIndex t ∧ triIndex t < startAt G+n

def ports (G : ℕ) : Finset ℕ := {25*G,45*G}
def copies (S : Finset ℕ) (G : ℕ) :=
  (S ×ˢ ports G).filter fun p => pairIndex p < 100*G

def Region (G i : ℕ) :=
  i < G ∨ i = 55*G ∨ i = 75*G ∨ (98*G < i ∧ i < 100*G)

structure Layout (J n G : ℕ) (P : ℤ) where
  S : Finset ℕ
  room : span J n ≤ G
  zero : 0 ∈ S
  left : 55*G ∈ S
  right : 75*G ∈ S
  region : ∀ i ∈ S, Region G i
  apart : Spaced S id (span J n)
  pairs : Spaced (Witness.pairs S) pairIndex (span J n)
  triples : Spaced (early S G) triIndex (span J n)
  before : ∀ t ∈ early S G, triIndex t + span J n ≤ 100*G
  twice : ∀ t ∈ cluster S G n, triMult t = 3 ∧ crossMult t = 1
  prescribe : (∑ t ∈ cluster S G n, (3:ℤ)^triIndex t) = 3^(100*G)*P

variable {J n G : ℕ} {P : ℤ}

lemma inPair {S : Finset ℕ} {p : Pair} (h : p ∈ pairs S) :
    p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≤ p.2 :=
  ⟨(mem_product.mp (mem_filter.mp h).1).1,(mem_product.mp (mem_filter.mp h).1).2,
    (mem_filter.mp h).2⟩

lemma inTriple {S : Finset ℕ} {t : Triple} (h : t ∈ trips S) :
    t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 := by
  simp only [trips,mem_filter,mem_product] at h
  exact ⟨h.1.1,h.1.2.1,h.1.2.2,h.2⟩

lemma inPort {i : ℕ} (h : i ∈ ports G) : i = 25*G ∨ i = 45*G := by
  simpa [ports] using h

lemma inCopy {S : Finset ℕ} {p : Pair} (h : p ∈ copies S G) :
    p.1 ∈ S ∧ (p.2=25*G ∨ p.2=45*G) ∧ p.1+p.2 < 100*G := by
  obtain ⟨h,e⟩ := mem_filter.mp h
  exact ⟨(mem_product.mp h).1,inPort (mem_product.mp h).2,e⟩

namespace Layout

variable (d : Layout J n G P)
include d

lemma size : n+2*J+6 ≤ G := d.room
lemma pos : 0 < G := by have := d.size; omega
lemma wide : startAt G+n ≤ shift G := by
  have := d.size
  unfold startAt shift
  omega

lemma maximum (i : ℕ) (hi : i ∈ d.S) : i < 100*G := by
  have := d.region i hi
  unfold Region at this
  have := d.pos
  omega

lemma portsApart : Spaced (ports G) id (span J n) := by
  intro i hi j hj ne
  have := inPort hi
  have := inPort hj
  have := d.room
  simp only [Gap, id_eq]
  omega

lemma copyRange (p : Pair) (hp : p ∈ copies d.S G) :
    (25*G ≤ pairIndex p ∧ pairIndex p < 26*G) ∨
    (45*G ≤ pairIndex p ∧ pairIndex p < 46*G) ∨ pairIndex p = 80*G := by
  obtain ⟨a,b,c⟩ := inCopy hp
  have h := d.region _ a
  unfold Region at h
  unfold pairIndex
  omega

lemma copiesApart : Spaced (copies d.S G) pairIndex (span J n) := by
  rintro ⟨i,x⟩ hi ⟨j,y⟩ hj hne
  obtain ⟨a,b,c⟩ := inCopy hi
  obtain ⟨e,f,g⟩ := inCopy hj
  have h := d.region _ a
  have l := d.region _ e
  have t : i = j ∨ Gap (span J n) i j :=
    or_iff_not_imp_left.mpr (d.apart i a j e)
  have ne : i ≠ j ∨ x ≠ y := by simpa only [ne_eq, Prod.mk.injEq,not_and_or] using hne
  have := d.room
  simp only [Region, pairIndex, Gap] at *
  omega

lemma portPairs (p : Pair) (hp : p ∈ Witness.pairs d.S) (i : ℕ) (hi : i ∈ ports G) :
    Gap (span J n) (pairIndex p) (id i) := by
  obtain ⟨a,b,_⟩ := inPair hp
  have x := d.region _ a
  have y := d.region _ b
  have := inPort hi
  have := d.room
  simp only [Region,Gap,pairIndex,id_eq] at *
  omega

lemma copyTriples (t : Triple) (ht : t ∈ early d.S G) (p : Pair) (hp : p ∈ copies d.S G) :
    Gap (span J n) (triIndex t) (pairIndex p) := by
  obtain ⟨a,b,c,ab,bc⟩ := inTriple (mem_filter.mp ht).1
  have x := d.region _ a
  have y := d.region _ b
  have z := d.region _ c
  have h := d.copyRange _ hp
  have := d.room
  simp only [Region,Gap,triIndex] at *
  omega

end Layout

end Erdos406Runs.Intervals
