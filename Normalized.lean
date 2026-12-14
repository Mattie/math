module

public import Charged

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p n k m B D H : ℕ} [Fact p.Prime] {r s ε : ℝ}

def Normal (p n m k : ℕ) [Fact p.Prime] (r s : ℝ) : Prop :=
  ∃ (g : Fin (n+1) → (PadicComplex p)[X]) (f : (PadicComplex p)[X])
    (J : Fin (n+1) → ℕ) (t i : ℕ),
    Pivot g J ∧ (∀ j, gn 1 (g j) ≤ 1) ∧ gn 1 f = 1 ∧
    (∀ j, (g j).coeff t = 0) ∧ f.coeff t = 1 ∧ m ≤ t ∧
    Last (f : PowerSeries (PadicComplex p)) r i ∧ m ≤ i ∧
    Last (initial (appendCol g f) : PowerSeries (PadicComplex p)) s k

def RadialResult (m k a H : ℕ) (r P A : ℝ) : Prop :=
  r^(k+a) ≤ r^m * P ∨ A * r^(k+a) ≤ P * r^(m+(H-m+(m-H)))

theorem radial_result {w P A : ℝ} {a : ℕ} (hr : 0 < r) (hw : 0 < w) (hp : 0 ≤ P)
    (ha : A ≤ P * w)
    (hb : w * r^(k+a) ≤ r^m * max (r^(H-m+(m-H))) (P*w)) :
    RadialResult m k a H r P A := by
  rcases le_total (r^(H-m+(m-H))) (P*w) with h|h
  · left
    rw [max_eq_right h,← mul_assoc,mul_comm _ w] at hb
    exact le_of_mul_le_mul_left hb hw
  right
  rw [max_eq_left h,← pow_add] at hb
  exact (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ r^(k+a))).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb hp)

theorem normal_bound (hn : Normal p n m k r s) (hr : 0 < r) (hr1 : r ≤ 1) (hs : 1 ≤ s)
    (hk : k ≤ m) (hB : 1 ≤ B) (hm : 2^(n+1)*B < m)
    (hH : 0 < H) (h1 : H ≤ m+D) (h2 : m ≤ H+D)
    (hmin : FloorNorm p m (2^(n+1)*B) ‖(H:PadicComplex p)‖)
    (hrb : r^B ≤ ε) (hε : factor n B D * ε < ‖(H:PadicComplex p)‖)
    (hd : Decay m B (tri (n+2)) r s ε) :
    RadialResult m k (tri (n+2)) H r (factor n B D) ‖(H:PadicComplex p)‖ := by
  obtain ⟨g,f,J,t,i,h,hg,hf,ht,hft,hmt,hi,hmi,hw⟩ := hn
  have hfr := gn_high hr hr1 hi hmi hf
  have he := (pow_pos hr B).le.trans hrb
  have hp := factor_one n B D
  have he1 := (le_mul_of_one_le_left he hp).trans_lt
    (hε.trans_le (IsUltrametricDist.norm_natCast_le_one _ _))
  obtain ⟨hJ,hl,hh⟩ := tails h hg hf ht hft hmt he1 hr hr1 hrb hfr
    (minor_decay g f hr hr1 hs hk hg hfr hw hd)
  obtain ⟨ha,c,hc,hc'⟩ := located g f J hJ (by rw [h.det,norm_one]) hB hm hg hf
    hH h1 h2 hmin he hε hl hh
  exact radial_result hr (gn_pos one_pos (last_ne_poly hw)) (zero_le_one.trans hp)
    ha (charged g f c hr hr1 hs hg hc hf hi hmi hw hc')
#print axioms normal_bound
end Multiplicity
