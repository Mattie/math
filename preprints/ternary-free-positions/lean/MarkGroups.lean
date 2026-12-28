module

public import MarkPlan

@[expose] public section

/-! The low and high marks and their only possible coincidence. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.MarkPlan
open Erdos406Runs.Witness Erdos406Runs.Restart Finset

variable {J n G : ℕ} {P : ℤ} {a b c x y z i j : ℕ}
variable (d : MarkPlan J n G P)

def E := insert 0 (d.I.image d.u)
def v (i : ℕ) := 100*G-2*d.u i + d.d i
def S := insert (55*G) (insert (75*G) (d.E ∪ d.I.image d.v))

lemma origin : 0 ∈ d.E := mem_insert_self ..
lemma mem (hi : i ∈ d.I) : d.u i ∈ d.E :=
  mem_insert_of_mem (mem_image_of_mem _ hi)

lemma sub : d.E ⊆ d.S := fun _ h =>
  mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ h))
lemma large (hi : i ∈ d.I) : d.v i ∈ d.S :=
  mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hi)))

lemma low (ha : a ∈ d.E) : a < G ∧ 3*span J n ∣ a := by
  rcases mem_insert.mp ha with rfl | ha
  · have h := d.room
    unfold span at h
    exact ⟨by omega,dvd_zero _⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  exact (d.small i hi).2

lemma high (hi : i ∈ d.I) :
    98*G < d.v i ∧ d.v i < 100*G ∧ d.v i + 2*d.u i = 100*G + d.d i ∧
    d.d i < span J n ∧ 0 < d.u i := by
  obtain ⟨a,b,c⟩ := d.small i hi
  have := Nat.le_of_dvd a c
  have := d.dist _ hi
  unfold v
  unfold span at *
  omega

lemma region (ha : a ∈ d.S) : Region G a := by
  simp only [S, mem_insert, mem_union, mem_image] at ha
  rcases ha with rfl|rfl|ha|⟨i,hi,rfl⟩
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inl (d.low ha).1
  · exact .inr (.inr (.inr ⟨(d.high hi).1,(d.high hi).2.1⟩))

lemma little (ha : a ∈ d.S) (lt : a < G) : a ∈ d.E := by
  simp only [S, mem_insert, mem_union, mem_image] at ha
  rcases ha with rfl|rfl|ha|⟨i,hi,rfl⟩
  · omega
  · omega
  · exact ha
  · have := d.high hi
    omega

lemma far (ha : a ∈ d.S) (lt : 98*G < a) : ∃ i ∈ d.I, d.v i = a := by
  simp only [S, mem_insert, mem_union, mem_image] at ha
  rcases ha with rfl|rfl|ha|ha
  · omega
  · omega
  · have := d.low ha
    omega
  · exact ha

lemma close {l r : ℕ} (hl : 3*span J n ∣ l) (hr : 3*span J n ∣ r)
    (h : ¬ Gap (3*span J n) l r) : l = r :=
  Classical.byContradiction fun ne => h (gap_mul hl hr ne)

lemma apart : Spaced d.S id (span J n) := by
  intro a ha b hb ne
  have ra := d.region ha
  have rb := d.region hb
  have room := d.room
  simp only [id_eq]
  by_contra no
  rcases (show a < G ∧ b < G ∨ 98*G < a ∧ 98*G < b by
    unfold Region at ra rb
    unfold Gap at no
    omega) with ⟨a',b'⟩ | ⟨a',b'⟩
  · have h := gap_mul (d.low (d.little ha a')).2 (d.low (d.little hb b')).2 ne
    unfold Gap at h no
    omega
  obtain ⟨i,hi,rfl⟩ := d.far ha a'
  obtain ⟨j,hj,rfl⟩ := d.far hb b'
  have := d.high hi
  have := d.high hj
  have hne : d.u i ≠ d.u j := fun e => ne (congrArg d.v (d.inj hi hj e))
  have h := gap_mul (d.small i hi).2.2 (d.small j hj).2.2 hne
  unfold Gap at h no
  omega

/-- Compare the two translated unordered pairs before inserting their offsets. -/
lemma mixed (ha : a ∈ d.E) (hb : b ∈ d.E) (hx : x ∈ d.E) (hy : y ∈ d.E)
    (hi : i ∈ d.I) (hj : j ∈ d.I) (ab : a ≤ b) (xy : x ≤ y)
    (h : ¬ Gap (span J n) (a+b+d.v i) (x+y+d.v j)) :
    (i=j ∧ a=x ∧ b=y) ∨ (a=d.u i ∧ b=d.u i ∧ x=d.u j ∧ y=d.u j) := by
  have l := d.high hi
  have r := d.high hj
  have e : a+b+2*d.u j = x+y+2*d.u i := by
    apply close (dvd_add (dvd_add (d.low ha).2 (d.low hb).2)
      (dvd_mul_of_dvd_right (d.small _ hj).2.2 _))
      (dvd_add (dvd_add (d.low hx).2 (d.low hy).2)
      (dvd_mul_of_dvd_right (d.small _ hi).2.2 _))
    unfold Gap at *
    omega
  rcases d.rule.repeated ha hb (d.mem hi) hx hy (d.mem hj) ab xy e with h'|h'
  · exact Or.inl ⟨d.inj hi hj h'.1,h'.2⟩
  · exact Or.inr h'

end Erdos406Runs.Intervals.MarkPlan
