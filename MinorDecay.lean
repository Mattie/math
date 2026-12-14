module

public import Tails
public import PolyWr

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p n k m B : ℕ} [Fact p.Prime] {r s ε : ℝ}

def Decay (m B a : ℕ) (r s ε : ℝ) : Prop :=
  ∀ S : ℕ, m+B ≤ S → ((S:ℝ)+1)^a * (s/r)^a ≤ ε * s^(S-m)

theorem scale_decay {a S : ℕ} (hr : 0 < r) (hrs : r ≤ s) (hk : k ≤ m)
    (hd : Decay m B a r s ε) (hS : m+B ≤ S) :
    (((S:ℝ)+1)*s)^a * (r^m * s^k) ≤ ε*s^S * (r^k * r^a) := by
  have hs := hr.trans_le hrs
  have hx : r^m * s^k ≤ s^m * r^k := by
    have h := pow_le_pow_right₀ ((one_le_div hr).mpr hrs) hk
    rw [div_pow,div_pow,div_le_div_iff₀ (by positivity) (by positivity),mul_comm (s^k)] at h
    exact h
  have hy := hd S hS
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)] at hy
  calc
    _ ≤ (((S:ℝ)+1)*s)^a * (s^m * r^k) := by gcongr
    _ = (((S:ℝ)+1)^a*s^a) * (s^m*r^k) := by rw [mul_pow]
    _ ≤ (ε*s^(S-m)*r^a) * (s^m*r^k) := by gcongr
    _ = ε*(s^(S-m)*s^m)*(r^k*r^a) := by ring
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel (by omega)]

theorem minor_decay (g : Fin n → (PadicComplex p)[X]) (f : (PadicComplex p)[X])
    (hr : 0 < r) (hr1 : r ≤ 1) (hs : 1 ≤ s) (hk : k ≤ m)
    (hg : ∀ i, gn 1 (g i) ≤ 1) (hf : gn r f ≤ r^m)
    (hw : Last (initial (appendCol g f) : PowerSeries (PadicComplex p)) s k)
    (hd : Decay m B (tri (n+1)) r s ε)
    (L : Fin (n+1) → ℕ) (hL : m+B ≤ ∑ i, L i) :
    ‖minor (appendCol g f) L‖ ≤ ε := by
  let S := ∑ i, L i
  let a := tri (n+1)
  have hs' := zero_lt_one.trans_le hs
  have h := polynomial_minor hs' (appendCol g f) L S
    (fun i => Finset.single_le_sum (f := L) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have ha := gn_compare hr (hr1.trans hs) hw
  have hb := (radial_aug hr hr1 g f hg).trans hf
  let W := initial (appendCol g f)
  have hc : gn s W * (r^k * r^a) ≤ r^m*s^k := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ r^a)).trans (by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right hb (by positivity))
  apply le_of_mul_le_mul_right _ (pow_pos hs' S)
  apply le_of_mul_le_mul_right _ (show 0 < r^k*r^a by positivity)
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ r^k*r^a)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (((S:ℝ)+1)*s)^a)).trans
    (scale_decay hr (hr1.trans hs) hk hd hL)
#print axioms minor_decay
end Multiplicity
