module

public import PrimarySample
public import SampleLocal
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

noncomputable section
namespace FibonacciSample
open FibonacciPrimary FibonacciMass Finset

theorem coprime_nat_order {a b : ℕ} (h : a.Coprime b) : IsCoprime (a:O) (b:O) := by
  simpa only [map_natCast] using h.isCoprime.map (Int.castRingHom O)

theorem primaryPower_order_dvd {d : ℕ} (hd : 0 < d) {x : O}
    (h : ∀ p ∈ newPrimes d, ((p^rankExponent p d:ℕ):O) ∣ x) :
    (primaryPower d:O) ∣ x := by
  unfold primaryPower
  have hh : ∀ p ∈ newPrimes d, ((p^((MeasureScout.step Nat.fib d).factorization p):ℕ):O) ∣ x := by
    intro p hp
    rw [(new_exponent hd hp).2.2.2]
    exact h p hp
  have hPr : ∀ p ∈ newPrimes d, p.Prime := fun p hp => (new_exponent hd hp).1
  revert hh hPr
  generalize newPrimes d = S
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    intro hS hK
    rw [prod_insert hp,Nat.cast_mul]
    apply IsCoprime.mul_dvd (coprime_nat_order ?_) (hS p (mem_insert_self _ _))
      (ih (fun q hq => hS q (mem_insert_of_mem hq)) fun q hq => hK q (mem_insert_of_mem hq))
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    apply Nat.coprime_pow_primes _ _ (hK p (mem_insert_self _ _)) (hK q (mem_insert_of_mem hq))
    intro he
    exact hp (he ▸ hq)

theorem primaryProduct_order_dvd {S : Finset ℕ} {x : O}
    (h : ∀ d ∈ S, 0 < d ∧ (primaryPower d:O) ∣ x) :
    (primaryProduct S:O) ∣ x := by
  induction S using Finset.induction_on with
  | empty => simp [primaryProduct]
  | insert a S ha ih =>
    unfold primaryProduct
    rw [prod_insert ha,Nat.cast_mul]
    have hSa : ∀ d ∈ S, 0 < d ∧ (primaryPower d:O) ∣ x := fun d hd =>
      h d (mem_insert_of_mem hd)
    have hh := h a (mem_insert_self _ _)
    have hc : (primaryPower a).Coprime (primaryProduct S) :=
      Nat.coprime_prod_right_iff.mpr fun d hd =>
        primaryPower_coprime hh.1 (hSa d hd).1 (by rintro rfl; exact ha hd)
    exact (coprime_nat_order hc).mul_dvd hh.2 (ih hSa)

theorem productAt_order_dvd {rs : List Row} (hrs : ∀ r ∈ rs, r.Valid)
    (hp : rs.Pairwise separated) {n : ℕ} {x : O} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hx : ∀ r ∈ rs, ∀ d ∈ rowRanks r n q, (primaryPower d:O) ∣ x) :
    (productAt rs n q:O) ∣ x := by
  induction rs with
  | nil => simp [productAt]
  | cons r rs ih =>
    obtain ⟨hsep,hp⟩ := List.pairwise_cons.mp hp
    have hr := hrs r (by simp)
    have hs : ∀ s ∈ rs, s.Valid := fun s hs => hrs s (List.mem_cons_of_mem _ hs)
    have hleft := primaryProduct_order_dvd (S:=rowRanks r n q) (x:=x)
      (fun d hd => ⟨rowRanks_pos hr hq0 hq1 hd,hx r (by simp) d hd⟩)
    have hright := ih hs hp (fun s s_mem d hd => hx s (List.mem_cons_of_mem _ s_mem) d hd)
    have hc : (primaryProduct (rowRanks r n q)).Coprime (productAt rs n q) := by
      unfold productAt
      apply Nat.coprime_list_prod_right_iff.mpr
      intro v hv
      obtain ⟨s,hs_mem,rfl⟩ := List.mem_map.mp hv
      have hsd := rowRanks_disjoint (n:=n) hr (hs s hs_mem) (hsep s hs_mem) hq0 hq1
      unfold primaryProduct
      refine Nat.coprime_prod_left_iff.mpr fun a ha =>
        Nat.coprime_prod_right_iff.mpr fun b hb => ?_
      exact primaryPower_coprime (rowRanks_pos hr hq0 hq1 ha)
        (rowRanks_pos (hs s hs_mem) hq0 hq1 hb)
        (fun eq => (Finset.disjoint_left.mp hsd) ha (by simpa only [eq] using hb))
    change ((primaryProduct (rowRanks r n q) * productAt rs n q:ℕ):O) ∣ x
    rw [Nat.cast_mul]
    exact (coprime_nat_order hc).mul_dvd hleft hright

end FibonacciSample
