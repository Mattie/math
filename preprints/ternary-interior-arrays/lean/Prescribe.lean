module

public import TripleWords
public import IntervalLift
public import TargetDigits

@[expose] public section

/-! The two inserts choose the linear term without touching the first residue. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Layout
open Erdos406Runs.Witness Erdos406Runs.Restart Finset

open Erdos406Runs.FirstZeroLow
variable {J n G j : ℕ} {P c w y : ℤ} {u : ℕ → ℤ} (d : Layout J n G P)

def seed (u : ℕ → ℤ) (w : ℤ) := d.initial u + 3^startAt G*(w%3^n)

lemma sqLow (u : ℕ → ℤ) : d.x*d.sq u ≡
    (d.beforeTerms crossMult+3^(100*G)*P) +
      (d.lowCopies u + 3^(100*G)*(u (45*G)+u (25*G))) [ZMOD (3:ℤ)^(startAt G+n)] := by
  have h : d.sq u ≡ d.lowSq u [ZMOD (3:ℤ)^(startAt G+n)] :=
    Int.ModEq.of_dvd (pow_dvd_pow _ d.wide) (Int.add_mul_emod_self_left ..)
  apply (d.xlow.mul h).trans
  rw [lowSq,mul_add]
  exact d.crossed.add (d.portTotal u)

lemma placed (u : ℕ → ℤ) (w : ℤ) (j : ℕ) :
    upperRow j d.x (d.sq u) (d.seed u w) ≡
      d.beforeRow u j + 3^startAt G *
        Pattern (w%3^n) (3*P + 2*(u (45*G)+u (25*G))) (8*P) j
      [ZMOD (3:ℤ)^(startAt G+n)] := by
  have a := ((d.sqLow u).mul_left (6*aa j)).add_left (d.seed u w)
  have b := ((d.xlow.pow 3).trans d.cube).mul_left (B j:ℤ)
  rw [upperRow,mul_assoc (6*aa j)]
  convert a.add b using 1
  rw [seed,d.expand,Pattern,coeff]
  unfold startAt
  rw [pow_succ]
  ring

include d in
lemma aim (y : ℤ) :
    ∃ u : ℕ → ℤ, (∀ i ∈ ports G, Word n (u i)) ∧
      3*P + 2*(u (45*G)+u (25*G)) ≡ y [ZMOD (3:ℤ)^n] := by
  obtain ⟨z,hz,lt,e⟩ := inverseTwo (y-3*P) n
  obtain ⟨s,t,hs,ht,sum⟩ := splitWord hz lt
  have p := d.pos
  refine ⟨fun i => if i = 45*G then s else t,?_,?_⟩
  · intro i _
    dsimp only
    split <;> assumption
  · have ne : 25*G ≠ 45*G := by omega
    simpa [ne,sum] using e.add_left (3*P)

lemma showRow (ok : ∀ i ∈ ports G, Word n (u i))
    (target : 3*P + 2*(u (45*G)+u (25*G)) ≡ y [ZMOD (3:ℤ)^n])
    (hc : 8*P ≡ c [ZMOD (3:ℤ)^n]) (hj : j ≤ J) (w : ℤ) :
    Visible (startAt G) n (upperRow j d.x (d.sq u) (d.seed u w)) (Pattern w y c j) := by
  have h : w%3^n ≡ w [ZMOD (3:ℤ)^n] := Int.emod_emod ..
  have q := ((h.add (target.mul_left (aa j))).add (hc.mul_left (cc j))).mul_left'
    (c:=(3:ℤ)^startAt G)
  rw [←pow_add] at q
  exact visible_iff.mpr ⟨_,d.beforeWord ok hj,(d.placed u w j).trans (q.add_left _)⟩

lemma interior (hc : 8*P ≡ c [ZMOD (3:ℤ)^n]) :
    Interior (layer G) (startAt G) J n d.x c := by
  have range : startAt G+n ≤ layer G := by
    have := d.wide
    unfold layer shift run at *
    omega
  refine ⟨d.first,range,?_⟩
  obtain ⟨s,q,e,lo,hi⟩ := d.cut
  obtain ⟨z,hz⟩ := hc.symm.dvd
  refine ⟨s,q+z,?_,lo,hi⟩
  rw [e,pow_add (3:ℤ) (startAt G)]
  linear_combination 3^startAt G * hz

theorem realize (hc : 8*P ≡ c [ZMOD (3:ℤ)^n]) :
    Realizes (layer G) (startAt G) J n d.x c := by
  intro w y N M
  obtain ⟨u,ok,e⟩ := d.aim y
  have h := d.interior hc
  have low := d.initialWord ok
  have nonneg : 0 ≤ d.seed u w := add_nonneg low.nonneg
    (mul_nonneg (pos3i _).le (Int.emod_nonneg _ (pos3i _).ne'))
  exact lift (by have := d.first.1; omega) h.2.1 d.first.2.1 d.first.2.2.1 nonneg
    (fun hw => (low.join hw).pad h.2.1) (fun _ hj => d.square hj ok)
    (fun _ hj => d.showRow ok e hc hj w) N M

end Erdos406Runs.Intervals.Layout
