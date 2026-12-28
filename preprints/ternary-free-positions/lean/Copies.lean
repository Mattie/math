module

public import LowCube

@[expose] public section

/-! Exactly two translated words reach the interval. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Layout
open Erdos406Runs.Witness Erdos406Runs.Restart Finset

variable {J n G j : ℕ} {P : ℤ} (d : Layout J n G P)
variable {u : ℕ → ℤ}

def lowCopies (u : ℕ → ℤ) := ∑ t ∈ copies d.S G, u t.2 * 3^pairIndex t

def reaches (S : Finset ℕ) (G n : ℕ) :=
  (S ×ˢ ports G).filter fun t => 100*G ≤ pairIndex t ∧ pairIndex t < startAt G+n

lemma twoCopies :
    reaches d.S G n = {(55*G,45*G), (75*G,25*G)} := by
  have r := d.size
  ext ⟨a,b⟩
  rw [reaches,Finset.mem_filter,Finset.mem_product]
  simp only [ports, mem_insert, mem_singleton,
    startAt, pairIndex, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨ha,hb⟩,l,m⟩
    have := d.region _ ha
    unfold Region at *
    omega
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨⟨d.left,.inr rfl⟩,by omega,by omega⟩
    · exact ⟨⟨d.right,.inl rfl⟩,by omega,by omega⟩

lemma portTotal (u : ℕ → ℤ) : d.b * insertWord G u ≡
    d.lowCopies u + 3^(100*G)*(u (45*G)+u (25*G)) [ZMOD (3:ℤ)^(startAt G+n)] := by
  have div := divideSum (d.S ×ˢ ports G) pairIndex (fun p => u p.2)
    (show 100*G ≤ startAt G+n by unfold startAt; omega)
  have p := d.pos
  have eq : d.b * insertWord G u =
      ∑ t ∈ d.S ×ˢ ports G, u t.2 * 3^pairIndex t := by
    unfold b marks insertWord
    rw [sum_product,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    dsimp only [pairIndex]
    rw [pow_add]
    ring
  have hit : (∑ t ∈ reaches d.S G n, u t.2 * 3^pairIndex t) =
      3^(100*G)*(u (45*G)+u (25*G)) := by
    have ne : (55*G,45*G) ∉ ({(75*G,25*G)} : Finset Pair) := by
      simp only [mem_singleton,Prod.mk.injEq]
      omega
    rw [d.twoCopies,sum_insert ne,sum_singleton]
    dsimp only [pairIndex]
    rw [show 55*G+45*G=100*G by omega,show 75*G+25*G=100*G by omega]
    ring
  rw [eq,←hit]
  exact div

lemma copyFit (ok : ∀ i ∈ ports G, Word n (u i)) (hj : j ≤ J)
    (t : Pair) (ht : t ∈ copies d.S G) :
    Word (span J n) (3*3^j*u t.2) := by
  have h := (mem_product.mp (mem_filter.mp ht).1).2
  rw [←pow_succ']
  exact ((ok _ h).shift _).pad (by unfold span; omega)

lemma copyEnd (t : Pair) (ht : t ∈ copies d.S G) :
    pairIndex t + span J n ≤ 100*G := by
  have := d.copyRange _ ht
  have := d.room
  omega

end Erdos406Runs.Intervals.Layout
