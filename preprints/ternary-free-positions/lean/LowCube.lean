module

public import SquareWords

@[expose] public section

/-! Reading the third block up to and including the prescribed interval. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals
open Erdos406Runs.Witness Erdos406Runs.Restart Finset

lemma divideSum {α : Type} (s : Finset α) (k : α → ℕ) (f : α → ℤ)
    {m n : ℕ} (h : m ≤ n) :
    (∑ t ∈ s, f t * 3^k t) ≡
    (∑ t ∈ s with k t < m, f t * 3^k t) +
    (∑ t ∈ s with m ≤ k t ∧ k t < n, f t * 3^k t) [ZMOD (3:ℤ)^n] := by
  have high := sum_high (s:=s.filter (fun t => n ≤ k t)) (k:=k)
    (n:=n) (fun _ ht => (mem_filter.mp ht).2) f
  have hsum : (∑ t ∈ s, f t * 3^k t) =
      (∑ t ∈ s with k t < m, f t * 3^k t) +
      (∑ t ∈ s with m ≤ k t ∧ k t < n, f t * 3^k t) +
      (∑ t ∈ s with n ≤ k t, f t * 3^k t) := by
    simp only [sum_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro t _
    split_ifs <;> omega
  rw [hsum]
  simpa only [add_zero] using high.add_left ((∑ t ∈ s with k t < m, f t * 3^k t) +
    (∑ t ∈ s with m ≤ k t ∧ k t < n, f t * 3^k t))

namespace Layout

variable {J n G j : ℕ} {P : ℤ} (d : Layout J n G P)

def beforeTerms (f : Triple → ℤ) :=
  ∑ t ∈ early d.S G, f t * 3^triIndex t

lemma throughCluster (f : Triple → ℤ) (z : ℤ)
    (hf : ∀ t ∈ cluster d.S G n, f t = z) :
    (∑ t ∈ trips d.S, f t * 3^triIndex t) ≡
      d.beforeTerms f + z * (3^(100*G)*P) [ZMOD (3:ℤ)^(startAt G+n)] := by
  have e : (∑ t ∈ cluster d.S G n, f t * 3^triIndex t) = z * (3^(100*G)*P) := by
    rw [← d.prescribe,mul_sum]
    exact sum_congr rfl fun t ht => by rw [hf _ ht]
  rw [←e]
  exact divideSum _ triIndex f (show 100*G ≤ startAt G+n by unfold startAt; omega)

lemma cube : d.b^3 ≡ d.beforeTerms triMult + 3*(3^(100*G)*P)
    [ZMOD (3:ℤ)^(startAt G+n)] := by
  rw [b,marksCu]
  exact d.throughCluster _ _ (fun t ht => (d.twice t ht).1)

lemma crossed : d.b * off d.S 3 ≡ d.beforeTerms crossMult + 3^(100*G)*P
    [ZMOD (3:ℤ)^(startAt G+n)] := by
  rw [b,marksOff]
  simpa only [one_mul] using d.throughCluster crossMult 1 (fun t ht => (d.twice t ht).2)

lemma small :
    0 ≤ d.beforeTerms triMult ∧
    3^(2*J) * (8 * d.beforeTerms triMult) ≤ (3:ℤ)^startAt G := by
  have a := d.size
  let m := startAt G - (2*J+4)
  have sep := d.triples.less (show 1 ≤ span J n by unfold span; omega)
  have room (t : Triple) (ht : t ∈ early d.S G) : triIndex t+1 ≤ m := by
    have l := d.before _ ht
    unfold m startAt
    unfold span at l
    omega
  have h := wordSum sep room (f:=fun _ => 1) (fun _ _ => Word.one (by decide))
  have le : d.beforeTerms triMult ≤ 6 * (∑ t ∈ early d.S G, 1 * (3:ℤ)^triIndex t) := by
    rw [mul_sum]
    apply sum_le_sum
    intro t _
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (by unfold triMult; split_ifs <;> decide) (pos3i _).le
  constructor
  · apply sum_nonneg
    intro t _
    exact mul_nonneg (by unfold triMult; split_ifs <;> decide) (pos3i _).le
  · have eq : startAt G = 2*J+4+m := by unfold m startAt; omega
    rw [eq,pow_add,pow_add]
    have z := mul_le_mul_of_nonneg_left (le.trans
      (mul_le_mul_of_nonneg_left h.lt.le (by decide))) (pos3i (2*J)).le
    have z' := mul_pos (pos3i (2*J)) (pos3i m)
    linarith only [z,z']

lemma xlow : d.x ≡ d.b [ZMOD (3:ℤ)^(startAt G+n)] :=
  Int.ModEq.of_dvd (pow_dvd_pow _ d.wide) (Int.add_mul_emod_self_left ..)

lemma cut : Cut d.x.toNat (2*J) (startAt G) n (8*P) := by
  have r := (((d.xlow.pow 3).trans d.cube).mul_left 8)
  have goal : 8*d.x^3 ≡ 3^startAt G * (8*P) + 8*d.beforeTerms triMult
      [ZMOD (3:ℤ)^(startAt G+n)] := by
    convert r using 1
    unfold startAt
    rw [pow_succ]
    ring
  obtain ⟨q,hq⟩ := goal.symm.dvd
  refine ⟨8*d.beforeTerms triMult,q,?_,?_,d.small.2⟩
  · rw [Int.toNat_of_nonneg d.first.2.1.nonneg]
    omega
  · exact le_trans (neg_nonpos.mpr (pos3i _).le)
      (mul_nonneg (pos3i _).le (mul_nonneg (by decide) d.small.1))
end Layout

end Erdos406Runs.Intervals
