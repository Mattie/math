module

public import MarkTriples

@[expose] public section

/-! Precisely the requested repeated triples reach the interval. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.MarkPlan
open Erdos406Runs.Witness Erdos406Runs.Restart Finset

variable {J n G : ℕ} {P : ℤ} {i : ℕ}
variable (d : MarkPlan J n G P)

def hit (i : ℕ) : Triple := (d.u i,d.u i,d.v i)

lemma hitSum (hi : i ∈ d.I) : triIndex (d.hit i) = 100*G + d.d i := by
  have := d.high hi
  dsimp only [hit,triIndex]
  omega

lemma hitMem (hi : i ∈ d.I) : d.hit i ∈ cluster d.S G n := by
  apply mem_filter.mpr
  constructor
  · have lt := d.high hi
    have lo := d.small i hi
    simp only [trips,mem_filter,mem_product,hit]
    exact ⟨⟨d.sub (d.mem hi),d.sub (d.mem hi),d.large hi⟩,le_rfl,by omega⟩
  · rw [d.hitSum hi]
    have := d.dist _ hi
    unfold startAt
    omega

lemma exactly : cluster d.S G n = d.I.image d.hit := by
  ext t
  constructor
  · intro ht
    obtain ⟨h,l,r⟩ := mem_filter.mp ht
    obtain ⟨a,b⟩ := d.loc h r
    have ra := d.low a
    have rb := d.low b
    obtain ⟨_,_,c,ab,_⟩ := inTriple h
    have g := d.region c
    have far : 98*G < t.2.2 := by
      unfold Region at g
      unfold triIndex at l
      omega
    obtain ⟨i,hi,v⟩ := d.far c far
    rw [triIndex,←v] at l r
    have e := d.triplePoint a b hi ab r
    refine mem_image.mpr ⟨i,hi,?_⟩
    dsimp only [hit]
    have hh : 0 < span J n := by unfold span; omega
    exact Prod.ext (show d.u i = t.1 by omega) (Prod.ext (show d.u i = t.2.1 by omega) v)
  · intro ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact d.hitMem hi

lemma weights (t : Triple) (ht : t ∈ cluster d.S G n) :
    triMult t = 3 ∧ crossMult t = 1 := by
  rw [d.exactly] at ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  have := d.high hi
  have := d.small i hi
  have ne : d.u i ≠ d.v i := by omega
  simp [hit,triMult,crossMult,ne]

lemma hitsTotal : (∑ t ∈ cluster d.S G n, (3:ℤ)^triIndex t) = 3^(100*G)*P := by
  have inj : Set.InjOn d.hit d.I := by
    intro i hi j hj he
    exact d.inj hi hj (congrArg Prod.fst he)
  rw [d.exactly,sum_image inj]
  refine Eq.trans ?_ (congrArg ((3:ℤ)^(100*G)*·) d.target)
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [d.hitSum hi,pow_add]

def layout : Layout J n G P where
  S := d.S
  room := by have := d.room; omega
  zero := d.sub d.origin
  left := mem_insert_self ..
  right := mem_insert_of_mem (mem_insert_self ..)
  region := fun _ h => d.region h
  apart := d.apart
  pairs := d.pairsApart
  triples := d.triplesApart
  before := d.earlyEnd
  twice := d.weights
  prescribe := d.hitsTotal

theorem layouts {n : ℕ} (hn : 0 < n) (J l : ℕ) :
    ∃ G ≤ 3*span J (l+n)*(208*n)^4, ∀ P : ℤ, 0 ≤ P → P < 3^n →
      Nonempty (Layout J (l+n) G (3^l*P)) := by
  obtain ⟨G,hG,h⟩ := scaledMarks hn J l
  exact ⟨G,hG,fun P hP lt => (h P hP lt).map layout⟩

end Erdos406Runs.Intervals.MarkPlan
