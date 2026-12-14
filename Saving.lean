module

public import Avoid

@[expose] public section

namespace Multiplicity
variable {p l L t m k b : ℕ} [hp : Fact p.Prime] {α : ℝ}

noncomputable def loss (l L : ℕ) (α : ℝ) : ℝ :=
  ↑((l+1)*L) / α + (l+1 : ℕ) + 2

theorem lower_cost (ha : 0 < α) (hL : l+1 < p^L) (hm : l+1 ≤ m) (ht : m ≤ t)
    (hk : IsLeast (attainable p (l+2) α m) k) {v : ℝ}
    (hv : v ≤ cost p (lowDegrees l b) t)
    (hsmall : v/α + (b + l + 1 : ℕ) < t) :
    v/α - ((t:ℝ) - m) - b - loss l L α ≤ saving (l+2) m k := by
  let c := (l+1)*L
  let x := (v - c) / α
  have hx : v/α = x + c/α := by unfold x; rw [sub_div]; ring
  have hlt : (m:ℝ) ≤ t := by exact_mod_cast ht
  by_cases hbig : ((l+1 : ℕ) : ℝ) + 2 < x
  swap
  · have hbase : (k:ℝ) ≤ (m:ℝ)-(l+1 : ℕ) := by
      rw [← Nat.cast_sub hm]
      exact_mod_cast hk.2 (baseline p α hm)
    rw [hx]
    unfold loss saving
    unfold c at *
    push_cast at *
    linarith [Nat.cast_nonneg (α := ℝ) b]
  have hs : x + ((b+l+1 : ℕ) : ℝ) < t := by linarith [show 0 ≤ (c:ℝ)/α by positivity]
  obtain ⟨a,ha',hat,hlo,hup,hsep⟩ := choose_degree (lowDegrees l b) hL t (b+l+1) x hbig hs
  have hdeg (i : Fin (l+1)) := (low_le l b i).trans_lt (show b+l < a by omega)
  have hc : (cost p (lowDegrees l b) a : ℝ) ≤ c := by
    exact_mod_cast (cost_cap p _ hdeg hsep)
  have he : α * ((t:ℝ)-a) + cost p (lowDegrees l b) a < cost p (lowDegrees l b) t := by
    have ht' := (lt_div_iff₀ ha).mp hup
    linarith
  let j := a - (l+1) + (b-l)
  have hj : a + (∑ i, lowDegrees l b i) = j + tri (l+2) := by
    rw [low_sum, tri_succ (l+1)]
    unfold j
    omega
  have hmin : k ≤ j := hk.2 (attainable_mono ht (cost_witness _ (low_inj l b) hdeg hat hj he))
  have hkn : k + (l+1) ≤ a + b := by unfold j at hmin; omega
  have hkr : (k:ℝ) + (l+1 : ℕ) ≤ (a:ℝ)+b := by exact_mod_cast hkn
  rw [hx]
  unfold saving loss
  unfold c
  push_cast at *
  linarith

end Multiplicity
