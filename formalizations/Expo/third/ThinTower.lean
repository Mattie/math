module

public import TowerIndex
public import FieldDigits
public import Weighted

@[expose] public section

/-!
# A sparse subsequence with a sharp iterated-logarithm error

At step `j` prepend a block of length `p ^ (T j + e)`, where `T` is the
power tower used in `star`. A digit sum in the new block costs at most
`(p - 1) * (T j + e)`. In the translated old block it increases by at
most one, even when carries occur.
-/

namespace Expo.Third

variable {p e f : ℕ}

private def towerValue (p j : ℕ) := (fun x : ℕ => p ^ x)^[j] 1

private theorem towerValue_succ (j : ℕ) :
    towerValue p (j + 1) = p ^ towerValue p j :=
  Function.iterate_succ_apply' _ j 1

private theorem towerValue_strict (hp : p.Prime) : StrictMono (towerValue p) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [towerValue_succ]
  exact Nat.lt_pow_self hp.one_lt

private theorem le_star_of_towerValue_le (hp : p.Prime) {j n : ℕ}
    (h : towerValue p j ≤ n) : j ≤ star p n := by
  have hmono := towerValue_strict hp
  have hne : {i : ℕ | n ≤ towerValue p i}.Nonempty := ⟨n, hmono.id_le n⟩
  have hn : n ≤ towerValue p (star p n) := Nat.sInf_mem hne
  exact hmono.le_iff_le.mp (h.trans hn)

private theorem digits_pow_sum (hp : p.Prime) (k : ℕ) :
    (Nat.digits p (p ^ k)).sum = 1 := by
  induction k with
  | zero => simp [Nat.digits_of_lt p 1 Nat.one_ne_zero hp.one_lt]
  | succ k ih => rw [pow_succ, Weighted.digit_sum_mul_base hp, ih]

/-- The bound on every shorter prefix costs one extra digit per step. -/
private theorem thin_blocks (hp : p.Prime) (e f : ℕ) :
    ∃ C : ℕ, ∀ j : ℕ, ∃ t : ℕ, e * (towerValue p j + e) ≤ t ∧ f + 1 ≤ t ∧
      ∀ h : ℕ, 1 ≤ h → h ≤ t →
        (p - 1) * h + e * (1 + (Nat.digits p (h - 1)).sum) ≤
          (p - 1) * t + e * j + C := by
  let t₀ := e * (1 + e) + f + 1
  refine ⟨e * (1 + t₀), ?_⟩
  intro j
  induction j with
  | zero =>
    refine ⟨t₀, ?_, ?_, ?_⟩
    · change e * (1 + e) ≤ t₀
      unfold t₀
      omega
    · unfold t₀
      omega
    intro h _ hh
    have hs := (Nat.digit_sum_le p (h - 1)).trans ((Nat.sub_le h 1).trans hh)
    rw [Nat.mul_zero, Nat.add_zero]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hh)
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left hs 1))
  | succ j ih =>
    obtain ⟨t, ht, hf, hprev⟩ := ih
    let P := p ^ (towerValue p j + e)
    refine ⟨P + t, ?_, hf.trans (Nat.le_add_left t P), ?_⟩
    · have hP : e * towerValue p (j + 1) ≤ P := by
        unfold P
        rw [towerValue_succ, pow_add, mul_comm]
        exact Nat.mul_le_mul_left _ (Nat.lt_pow_self hp.one_lt).le
      rw [Nat.mul_add] at ht ⊢
      exact Nat.add_le_add hP (by omega)
    intro h hh hhi
    by_cases hP : h ≤ P
    · have hs : e * (Nat.digits p (h - 1)).sum ≤ (p - 1) * t := by
        calc
          _ ≤ e * ((p - 1) * (towerValue p j + e)) := Nat.mul_le_mul_left e
            (Envelope.digits_le hp (show h - 1 < P by omega))
          _ = (p - 1) * (e * (towerValue p j + e)) := mul_left_comm _ _ _
          _ ≤ _ := Nat.mul_le_mul_left _ ht
      have := Nat.mul_le_mul_left (p - 1) hP
      simp only [Nat.mul_add, Nat.mul_one]
      omega
    · let z := h - P
      have hz : z + P = h := Nat.sub_add_cancel (by omega)
      have hprev' := hprev z (by omega) (by omega)
      have hs : (Nat.digits p (h - 1)).sum ≤ (Nat.digits p (z - 1)).sum + 1 := by
        rw [show h - 1 = z - 1 + P by omega]
        have hpow : (Nat.digits p P).sum = 1 := digits_pow_sum hp _
        exact (Weighted.digit_sum_add_le hp (z - 1) P).trans_eq (by rw [hpow])
      have hcost := Nat.mul_le_mul_left e hs
      have hlen : (p - 1) * (z + P) = (p - 1) * h := by rw [hz]
      simp only [Nat.mul_add, Nat.mul_one] at hprev' hcost hlen ⊢
      omega

/-- Rounding the desired cost to a strict upper multiple, with a further
fixed offset of `e + 1`, makes the final power larger than twice the block. -/
private theorem thin_round (hp : p.Prime) (he : 1 ≤ e) {t w : ℕ}
    (ht : (p - 1) * t ≤ w) :
    ∃ a : ℕ, 2 * t < p ^ a ∧ w < e * (p - 1) * a ∧
      e * (p - 1) * a ≤ w + e * (p - 1) * (e + 2) := by
  let D := e * (p - 1)
  let b := w / D + 1
  have hd : 0 < D := Nat.mul_pos he (Nat.sub_pos_of_lt hp.one_lt)
  have hb : w < D * b := Nat.lt_mul_div_succ w hd
  have hb' : D * b ≤ w + D := by
    unfold b
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have htb : t < e * b := by
    by_contra! h
    have hbad := Nat.mul_le_mul_left (p - 1) h
    rw [← mul_assoc, mul_comm (p - 1) e] at hbad
    exact hb.not_ge (hbad.trans ht)
  have hpow : t < p ^ e * p ^ b := htb.trans_le
    (Nat.mul_le_mul (Nat.lt_pow_self hp.one_lt).le (Nat.lt_pow_self hp.one_lt).le)
  refine ⟨e + b + 1, ?_, ?_, ?_⟩
  · rw [pow_succ', pow_add]
    exact (Nat.mul_lt_mul_of_pos_left hpow (by decide : 0 < 2)).trans_le
      (Nat.mul_le_mul_right _ hp.two_le)
  · change w < D * (e + b + 1)
    exact hb.trans_le (Nat.mul_le_mul_left D (by omega))
  · change D * (e + b + 1) ≤ w + D * (e + 2)
    simp only [Nat.mul_add, Nat.mul_one, Nat.mul_two]
    omega

/-- Arbitrarily large orders for which the digit cost of every required
shift is strictly below the available precision. The discrepancy from
the logarithmic bound is at most `e * star p n / (p - 1)` plus a constant. -/
theorem thin_tower {p e f : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hf : 1 ≤ f) :
    ∃ C : ℕ, ∀ N : ℕ, ∃ a t : ℕ, t < p ^ a ∧ 2 ≤ p ^ a - t + f + 1 ∧
      N ≤ p ^ a - t + f + 1 ∧
      (∀ h : ℕ, 1 ≤ h → h ≤ t →
        (p - 1) * h + e * (1 + (Nat.digits p (h - 1)).sum) < e * (p - 1) * a) ∧
      (p - 1) * ((p ^ a - t + f + 1) + e * Nat.clog p (p ^ a - t + f + 1)) ≤
        (p - 1) * (p ^ a) + e * star p (p ^ a - t + f + 1) + C := by
  obtain ⟨C₀, hblocks⟩ := thin_blocks hp e f
  refine ⟨(p - 1) * (f + 1) + C₀ + e * (p - 1) * (e + 2), ?_⟩
  intro N
  obtain ⟨t, hT, htf, hcost⟩ := hblocks N
  have hT' : towerValue p N ≤ t :=
    (Nat.le_add_right _ e).trans ((Nat.le_mul_of_pos_left _ he).trans hT)
  have hN : N ≤ t := ((towerValue_strict hp).id_le N).trans hT'
  let w := (p - 1) * t + e * N + C₀
  obtain ⟨a, hpow, hlo, hhi⟩ := thin_round hp he (t := t) (w := w) (by unfold w; omega)
  refine ⟨a, t, by omega, by omega, by omega, fun h h₁ h₂ => (hcost h h₁ h₂).trans_lt hlo, ?_⟩
  let n := p ^ a - t + f + 1
  have htn : t ≤ n := by unfold n; omega
  have hnp : n ≤ p ^ a := by unfold n; omega
  have hs := Nat.mul_le_mul_left e (le_star_of_towerValue_le hp (hT'.trans htn))
  have hlog := Nat.mul_le_mul_left (e * (p - 1)) (Nat.clog_le_of_le_pow hnp)
  have hlen : (p - 1) * (n + t) = (p - 1) * (p ^ a + (f + 1)) := by
    rw [show n + t = p ^ a + (f + 1) by unfold n; omega]
  rw [Nat.mul_add (p - 1) n t, Nat.mul_add (p - 1) (p ^ a) (f + 1)] at hlen
  change (p - 1) * (n + e * Nat.clog p n) ≤
    (p - 1) * p ^ a + e * star p n + ((p - 1) * (f + 1) + C₀ + e * (p - 1) * (e + 2))
  rw [Nat.mul_add, ← mul_assoc (p - 1) e, mul_comm (p - 1) e]
  unfold w at hhi
  omega

end Expo.Third
