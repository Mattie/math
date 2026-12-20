module

public import MarkGroups

@[expose] public section

/-! All pairs of distinct unordered pairs are separated. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.MarkPlan
open Erdos406Runs.Witness Erdos406Runs.Restart Finset

variable {J n G : ℕ} {P : ℤ} {a b c x y z i j k l : ℕ}
variable (d : MarkPlan J n G P)

private lemma vpair (hi : i ∈ d.I) (hj : j ∈ d.I) (hk : k ∈ d.I) (hl : l ∈ d.I)
    (ab : d.v i ≤ d.v j) (xy : d.v k ≤ d.v l)
    (no : ¬ Gap (span J n) (d.v i + d.v j) (d.v k + d.v l)) :
    d.v i = d.v k ∧ d.v j = d.v l := by
  have := d.high hi
  have := d.high hj
  have := d.high hk
  have := d.high hl
  have e : d.u i + d.u j = d.u k + d.u l := by
    apply close (dvd_add (d.small _ hi).2.2 (d.small _ hj).2.2)
      (dvd_add (d.small _ hk).2.2 (d.small _ hl).2.2)
    unfold Gap at no ⊢
    omega
  rcases d.rule.sums (d.mem hi) (d.mem hj) (d.mem hk) (d.mem hl) e with h|h
  · exact ⟨congrArg d.v (d.inj hi hk h.1),congrArg d.v (d.inj hj hl h.2)⟩
  · have := congrArg d.v (d.inj hi hl h.1)
    have := congrArg d.v (d.inj hj hk h.2)
    omega

private lemma closePair (ha : a ∈ d.S) (hb : b ∈ d.S) (hx : x ∈ d.S) (hy : y ∈ d.S)
    (ab : a ≤ b) (xy : x ≤ y) (no : ¬ Gap (span J n) (a+b) (x+y)) :
    a=x ∧ b=y := by
  by_cases e : a=x
  · refine ⟨e,?_⟩
    by_contra ne
    have l := d.apart b hb y hy ne
    simp only [id_eq,Gap] at no l
    omega
  by_cases f : b=y
  · have l := d.apart a ha x hx e
    simp only [id_eq,Gap] at no l
    omega
  have loc : (b < G ∧ y < G) ∨
      (a < G ∧ x < G ∧ 98*G < b ∧ 98*G < y) ∨ (98*G < a ∧ 98*G < x) := by
    have := d.region ha
    have := d.region hb
    have := d.region hx
    have := d.region hy
    have := d.room
    unfold Region Gap at *
    omega
  rcases loc with ⟨l,r⟩|⟨m,q,l,r⟩|⟨l,r⟩
  · have A := d.little ha (by omega)
    have B := d.little hb l
    have X := d.little hx (by omega)
    have Y := d.little hy r
    have eq : a+b=x+y := by
      apply close (dvd_add (d.low A).2 (d.low B).2) (dvd_add (d.low X).2 (d.low Y).2)
      unfold Gap at no ⊢
      omega
    have := d.rule.sums A B X Y eq
    omega
  · obtain ⟨i,hi,rfl⟩ := d.far hb l
    obtain ⟨j,hj,rfl⟩ := d.far hy r
    have h := d.mixed d.origin (d.little ha m) d.origin (d.little hx q) hi hj
      (Nat.zero_le _) (Nat.zero_le _) (by simpa using no)
    have := d.high hi
    omega
  · obtain ⟨i,hi,rfl⟩ := d.far ha l
    obtain ⟨j,hj,rfl⟩ := d.far hb (by omega)
    obtain ⟨k,hk,rfl⟩ := d.far hx r
    obtain ⟨l,hl,rfl⟩ := d.far hy (by omega)
    exact d.vpair hi hj hk hl ab xy no

lemma pairsApart : Spaced (pairs d.S) pairIndex (span J n) := by
  intro x hx y hy ne
  obtain ⟨a,b,ab⟩ := inPair hx
  obtain ⟨c,e,ce⟩ := inPair hy
  by_contra no
  have := d.closePair a b c e ab ce no
  exact ne (Prod.ext this.1 this.2)

end Erdos406Runs.Intervals.MarkPlan
