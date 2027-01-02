module

public import MarkPairs

@[expose] public section

/-! All triples below the prescribed interval are separated. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.MarkPlan
open Erdos406Runs.Witness Erdos406Runs.Restart Finset

variable {J n G : ℕ} {P : ℤ} {a b c x y z i j : ℕ}
variable (d : MarkPlan J n G P)

lemma triplePoint (ha : a ∈ d.E) (hb : b ∈ d.E) (hi : i ∈ d.I)
    (ab : a ≤ b) (lo : a+b+d.v i < startAt G+n) :
    a+b+d.v i+span J n ≤ 100*G ∨ (a=d.u i ∧ b=d.u i) := by
  have h := d.high hi
  have t := d.dist i hi
  have s : n ≤ span J n := by unfold span; omega
  unfold startAt at lo
  by_cases eq : a+b = d.u i + d.u i
  · have := d.rule.sums ha hb (d.mem hi) (d.mem hi) eq
    omega
  · have u := (d.small i hi).2.2
    have := gap_mul (dvd_add (d.low ha).2 (d.low hb).2) (dvd_add u u) eq
    unfold Gap at *
    omega

lemma loc {t : Triple} (ht : t ∈ trips d.S) (lo : triIndex t < startAt G+n) :
    t.1 ∈ d.E ∧ t.2.1 ∈ d.E := by
  obtain ⟨a,b,c,ab,bc⟩ := inTriple ht
  have h := d.region b
  have := d.room
  unfold Region at h
  unfold span at *
  unfold triIndex startAt at lo
  exact ⟨d.little a (by omega),d.little b (by omega)⟩

lemma earlyEnd (t : Triple) (ht : t ∈ early d.S G) :
    triIndex t + span J n ≤ 100*G := by
  obtain ⟨ht,u⟩ := mem_filter.mp ht
  have lo : triIndex t < startAt G+n := by unfold startAt; omega
  obtain ⟨l,r⟩ := d.loc ht lo
  have hl := d.low l
  have hr := d.low r
  obtain ⟨_,_,c,ab,_⟩ := inTriple ht
  have h := d.room
  by_cases f : 98*G < t.2.2
  · obtain ⟨i,hi,hv⟩ := d.far c f
    rw [triIndex,←hv] at lo u ⊢
    have := d.triplePoint l r hi ab lo
    have := d.high hi
    omega
  · unfold triIndex
    have g := d.region c
    unfold Region at g
    omega

set_option maxHeartbeats 800000 in
lemma triplesApart : Spaced (early d.S G) triIndex (span J n) := by
  rintro ⟨a,b,c⟩ h ⟨x,y,z⟩ g ne
  by_contra no
  obtain ⟨h,l⟩ := mem_filter.mp h
  obtain ⟨g,r⟩ := mem_filter.mp g
  obtain ⟨ha,hb⟩ := d.loc h (by unfold startAt; omega)
  obtain ⟨hx,hy⟩ := d.loc g (by unfold startAt; omega)
  obtain ⟨_,_,hc,ab,bc⟩ := inTriple h
  obtain ⟨_,_,hz,xy,yz⟩ := inTriple g
  have ra := d.low ha
  have rb := d.low hb
  have rx := d.low hx
  have ry := d.low hy
  have rc := d.region hc
  have rz := d.region hz
  have := d.room
  dsimp only [triIndex] at *
  have groups : (c < G ∧ z < G) ∨ c = z ∨ (98*G < c ∧ 98*G < z) := by
    unfold Region at rc rz
    unfold Gap at no
    omega
  rcases groups with ⟨cl,zl⟩|ce|⟨ch,zh⟩
  · have lc := d.little hc cl
    have lz := d.little hz zl
    have eq : a+b+c = x+y+z := by
      apply close (dvd_add (dvd_add ra.2 rb.2) (d.low lc).2)
        (dvd_add (dvd_add rx.2 ry.2) (d.low lz).2)
      unfold Gap at no ⊢
      omega
    have := d.rule.sorted ha hb lc hx hy lz ab bc xy yz eq
    exact ne (Prod.ext this.1 (Prod.ext this.2.1 this.2.2))
  · have eq : a+b = x+y := by
      apply close (dvd_add ra.2 rb.2) (dvd_add rx.2 ry.2)
      unfold Gap at no ⊢
      omega
    have := d.rule.sums ha hb hx hy eq
    exact ne (Prod.ext (show a=x by omega) (Prod.ext (show b=y by omega) ce))
  · obtain ⟨i,hi,rfl⟩ := d.far hc ch
    obtain ⟨j,hj,rfl⟩ := d.far hz zh
    rcases d.mixed ha hb hx hy hi hj ab xy no with ⟨rfl,rfl,rfl⟩|h'
    · exact ne rfl
    · have := d.high hi
      omega

end Erdos406Runs.Intervals.MarkPlan
