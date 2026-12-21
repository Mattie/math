module

public import IndexDeepPower

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 230000
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates

variable {p e d n : ℕ}

theorem indexDeep_one_cost (h : IndexRootParameters p e d) (hd : 400 < d)
    (he : e = (Nat.fib d).factorization p)
    (x : IndexDeepRing p e d) {r : ℕ} (hr : allowed .oneNeg r)
    (hx : (poly .oneNeg r).eval₂ (indexRootReduce p (2*(2*(2*e))) d) x = 0)
    (b : Cell) (hb : allowed b.1 b.2) (hs : b.1.positive = false)
    (k : ℕ) (hk : k=2 ∨ k=4 ∨ k=6) (hR : r*b.1.slope = b.2 + d*k) :
    (indexGate b).eval₂ (indexRootReduce p (2*(2*(2*e))) d) x ∣ (p:IndexDeepRing p e d)^e := by
  let f := indexRootReduce p (2*(2*(2*e))) d
  let q := f Packed.q
  have hq : IsUnit (q^b.2) := ((rootUnit_inv .oneNeg).map f).pow _
  have hx₂ : x^2 = q^r := indexGate_power f x hr hx
  refine (indexDeep_full_dvd f x hb).trans ?_
  have hbq : f (rootUnit b.1) = q := by simp [rootUnit,hs,q]
  rw [pow_mul x 2,hx₂,hbq,← pow_mul,hR,pow_add,pow_mul q d]
  have heq : q^b.2*(q^d)^k-q^b.2 = q^b.2*((q^d)^k-1) := by ring
  rw [heq]
  apply dvd_trans _ (indexDeep_power_cost h hd he k hk)
  simpa only [one_mul] using mul_dvd_mul (show q^b.2 ∣ (1:IndexDeepRing p e d) from hq.dvd) (dvd_refl ((q^d)^k-1))

def IndexDeepMatch (p e d : ℕ) (a : IndexLabel) (r : ℕ) (bad : Finset Cell) (b : Cell) :=
  IsUnit (indexEval p e d a (indexGate b)) ∨
    b ∈ bad ∧ ∃ k : ℕ, (k=2 ∨ k=4 ∨ k=6) ∧ r*b.1.slope = b.2 + d*k

private theorem indexDeep_prod {ι R : Type} [CommMonoid R] (E : Finset ι) (w : ι → Cell)
    (hw : Function.Injective w) (bad : Finset Cell) (b : ℕ) (hh : bad.card ≤ b)
    (f : ι → R) (z : R)
    (hd : ∀ j ∈ E, IsUnit (f j) ∨ w j ∈ bad ∧ f j ∣ z) :
    (∏ j ∈ E, f j) ∣ z^b := by
  classical
  let B := E.filter (fun j => w j ∈ bad)
  have hB : B.card ≤ b := by
    rw [← Finset.card_image_of_injective B hw]
    exact (Finset.card_le_card (show B.image w ⊆ bad from by
      intro c hc
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hc
      exact (Finset.mem_filter.mp hj).2)).trans hh
  have hD (j : ι) (hj : j ∈ E) : f j ∣ if w j ∈ bad then z else 1 := by
    rcases hd j hj with hu|⟨hb,h⟩
    · exact hu.dvd
    · rw [ite_eq_left hb]
      exact h
  have he : (∏ j ∈ E, if w j ∈ bad then z else 1) = z^B.card := by
    rw [← Finset.prod_filter,Finset.prod_const]
  exact (Finset.prod_dvd_prod_of_dvd f _ hD).trans (he.symm ▸ pow_dvd_pow z hB)

theorem indexDeep_eval_dvd (h : IndexRootParameters p e d) (hd : 400 < d)
    (he : e = (Nat.fib d).factorization p) (x : IndexDeepRing p e d) {a : IndexLabel}
    (hx : indexDeepOne p e d x = (indexRootPoint p e d a.1 a.2 : IndexRootRing p e d))
    {r : ℕ} (hr : allowed .oneNeg r)
    (hg : (poly .oneNeg r).eval₂ (indexRootReduce p (2*(2*(2*e))) d) x = 0)
    (b : Cell) (hb : allowed b.1 b.2) (hs : b.1.positive = false)
    (bad : Finset Cell) (hE : IndexDeepMatch p e d a r bad b) :
    let f := eval₂RingHom (indexRootReduce p (2*(2*(2*e))) d) x
    IsUnit (f (indexGate b)) ∨ b ∈ bad ∧ f (indexGate b) ∣ (p:IndexDeepRing p e d)^e := by
  dsimp only
  rcases hE with hu|⟨hb',l,hl,hR⟩
  · left
    apply indexDeepOne_unit
    change IsUnit (indexDeepOne p e d ((indexGate b).eval₂ (indexRootReduce p (2*(2*(2*e))) d) x))
    unfold indexDeepOne at hx ⊢
    rw [indexMoreReduce_eval,hx]
    exact hu
  · right
    exact ⟨hb',indexDeep_one_cost h hd he x hr hg b hb hs l hl hR⟩

private theorem indexDeep_product_at {ι R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (g : ι → R) (E : Finset ι) (p : S) (e b : ℕ)
    (h : (∏ j ∈ E, f (g j)) ∣ (p^e)^b) : f (∏ j ∈ E, g j) ∣ p^(e*b) := by
  rw [map_prod,pow_mul]
  exact h


theorem indexDeep_prior_cost {N : ℕ} (cells : Fin N → Cell) (hinj : Function.Injective cells)
    (hall : ∀ j, allowed (cells j).1 (cells j).2) (h : IndexRootParameters p e d) (hd : 400 < d)
    (he : e = (Nat.fib d).factorization p)
    (x : IndexDeepRing p e d) {a : IndexLabel}
    (hx : indexDeepOne p e d x = (indexRootPoint p e d a.1 a.2 : IndexRootRing p e d))
    {i : Fin N} (hi : (cells i).1 = .oneNeg)
    (hg : (indexGate (cells i)).eval₂ (indexRootReduce p (2*(2*(2*e))) d) x = 0)
    (k : ℕ) (bad : Finset Cell) (b : ℕ) (hh : bad.card ≤ b)
    (hE : ∀ j ∈ indexEarlierHigh cells i k,
      IndexDeepMatch p e d a (cells i).2 bad (cells j)) :
    (∏ j ∈ indexEarlierHigh cells i k, indexGate (cells j)).eval₂
      (indexRootReduce p (2*(2*(2*e))) d) x ∣ (p:IndexDeepRing p e d)^(e*b) := by
  classical
  let E := indexEarlierHigh cells i k
  let f := eval₂RingHom (indexRootReduce p (2*(2*(2*e))) d) x
  have hr : allowed .oneNeg (cells i).2 := by
    have hs := hall i
    rw [hi] at hs
    exact hs
  have hg' : (poly .oneNeg (cells i).2).eval₂ (indexRootReduce p (2*(2*(2*e))) d) x = 0 := by
    unfold indexGate at hg
    rw [hi] at hg
    exact hg
  have hpay (j : Fin N) (hj : j ∈ E) :
      IsUnit (f (indexGate (cells j))) ∨ cells j ∈ bad ∧
        f (indexGate (cells j)) ∣ (p:IndexDeepRing p e d)^e := by
    have hs := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2.2
    rw [hi] at hs
    exact indexDeep_eval_dvd h hd he x hx hr hg' (cells j) (hall j)
      hs bad (hE j hj)
  have hprod := indexDeep_prod E cells hinj bad b hh
    (fun j => f (indexGate (cells j))) ((p:IndexDeepRing p e d)^e) hpay
  exact indexDeep_product_at f (fun j => indexGate (cells j)) E (p:IndexDeepRing p e d) e b hprod

end FibFrame.Gates
