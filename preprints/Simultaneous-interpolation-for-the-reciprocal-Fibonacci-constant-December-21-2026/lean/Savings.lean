module

public import Clearing

/- Exactly six intervals survive in one period of the floor correction. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Finset Filter Topology
namespace MeasureScout.Savings

open Density Clearing

def bundle (f : ℕ → ℝ) (j : ℕ) : ℝ :=
    (f (168*j+24) - f (168*j+28)) +
    (f (168*j+48) - f (168*j+56)) +
    (f (168*j+72) - f (168*j+84)) +
    (f (168*j+96) - f (168*j+105)) +
    (f (168*j+120) - f (168*j+126)) +
    (f (168*j+144) - f (168*j+147))

def gate (u : ℕ) (x : ℝ) (v : ℕ) := if v ≤ u then x else 0

def saved (u : ℕ) : Prop := u/28 + u/21 < u/24 + u/24

instance (u : ℕ) : Decidable (saved u) := by unfold saved; infer_instance

set_option maxHeartbeats 800000 in
lemma bundle_gate (x : ℝ) (u j : ℕ) :
    bundle (gate u x) j = if j = u/168 ∧ saved u then x else 0 := by
  unfold bundle gate saved
  repeat' first | omega | split | ring

lemma gate_sum (x : ℝ) (u N : ℕ) :
    ∑ j ∈ range N, bundle (gate u x) j =
      if u/168 < N ∧ saved u then x else 0 := by
  simp_rw [bundle_gate]
  by_cases h : saved u
  · simp [h, mem_range]
  · simp [h]

lemma ledger (x : ℝ) (hx : 0 ≤ x) (u N : ℕ) :
    (if 21 ≤ u ∧ ¬ saved u then x else 0) + ∑ j ∈ range N, bundle (gate u x) j ≤ gate u x 21 := by
  rw [gate_sum]
  unfold saved gate
  split_ifs <;> first | omega | simp [hx]

lemma scaled_div {n d k b : ℕ} (hk : 0 < k) (hb : 168 = b*k) :
    168*n/d/k = b*n/d := by
  rw [Nat.div_div_eq_div_mul,hb,show b*k*n=b*n*k by ring,Nat.mul_div_mul_right _ _ hk]

lemma paid_iff {n d : ℕ} (hd : 0 < d) :
    paid n d ↔ 21 ≤ 168*n/d ∧ ¬ saved (168*n/d) := by
  unfold saved paid
  rw [Nat.le_div_iff_mul_le hd, scaled_div (k:=28) (b:=6) (by decide) (by decide),
      scaled_div (k:=21) (b:=8) (by decide) (by decide),
      scaled_div (k:=24) (b:=7) (by decide) (by decide)]
  omega

lemma log_big (n : ℕ) : lg (mult n) =
    ∑ d ∈ Ioc 0 (168*n), if paid n d then atom d else 0 := by
  rw [log_mult]
  refine sum_subset (fun d hd => ?_) (fun d hd ha => ?_)
  · simp only [mem_Ioc] at hd ⊢
    omega
  · simp only [mem_Ioc] at hd ha
    exact ite_eq_right (by unfold paid; omega)

def account (n k : ℕ) := B (168*n/k)

lemma bundle_log (n j : ℕ) : bundle (account n) j =
    ∑ d ∈ Ioc 0 (168*n), bundle (gate (168*n/d) (atom d)) j := by
  have he (k : ℕ) (hk : 0 < k) :
      account n k = ∑ d ∈ Ioc 0 (168*n), gate (168*n/d) (atom d) k :=
    B_expand (168*n) k hk
  unfold bundle
  simp only [sum_add_distrib, sum_sub_distrib]
  rw [he (168*j+24) (by omega)]
  rw [he (168*j+28) (by omega)]
  rw [he (168*j+48) (by omega)]
  rw [he (168*j+56) (by omega)]
  rw [he (168*j+72) (by omega)]
  rw [he (168*j+84) (by omega)]
  rw [he (168*j+96) (by omega)]
  rw [he (168*j+105) (by omega)]
  rw [he (168*j+120) (by omega)]
  rw [he (168*j+126) (by omega)]
  rw [he (168*j+144) (by omega)]
  rw [he (168*j+147) (by omega)]

theorem partial_bound (n N : ℕ) :
    lg (mult n) + ∑ j ∈ range N, bundle (account n) j ≤ B (8*n) := by
  have he : B (8*n) = ∑ d ∈ Ioc 0 (168*n), gate (168*n/d) (atom d) 21 := by
    rw [show 8*n = 168*n/21 by omega]
    exact B_expand _ _ (by decide)
  rw [he, log_big]
  simp_rw [bundle_log]
  rw [sum_comm (f := fun j d => bundle (gate (168*n/d) (atom d)) j), ← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  have hd' := (mem_Ioc.mp hd).1
  rw [if_congr (paid_iff hd') rfl rfl]
  exact ledger _ (atom_nonneg hd') _ _

lemma exact_ledger (x : ℝ) (u n : ℕ) (hu : u ≤ 168*n) :
    (if 21 ≤ u ∧ ¬ saved u then x else 0) + ∑ j ∈ range n, bundle (gate u x) j = gate u x 21 := by
  rw [gate_sum]
  unfold saved gate
  split_ifs <;> first | omega | ring

theorem full_cost (n : ℕ) :
    lg (mult n) + ∑' j : ℕ, bundle (account n) j = B (8*n) := by
  have hz : ∀ j ∉ range n, bundle (account n) j = 0 := by
    intro j hj
    rw [bundle_log]
    refine sum_eq_zero fun d _ => ?_
    rw [bundle_gate]
    have hh := Nat.div_le_self (168*n) d
    rw [ite_eq_right (by unfold saved; simp at hj; omega)]
  have he : B (8*n) = ∑ d ∈ Ioc 0 (168*n), gate (168*n/d) (atom d) 21 := by
    rw [show 8*n = 168*n/21 by omega]
    exact B_expand _ _ (by decide)
  rw [he, log_big, tsum_eq_sum hz]
  simp_rw [bundle_log]
  rw [sum_comm (f := fun j d => bundle (gate (168*n/d) (atom d)) j), ← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  rw [if_congr (paid_iff (mem_Ioc.mp hd).1) rfl rfl]
  exact exact_ledger _ _ _ (Nat.div_le_self _ _)

lemma bundle_range (n j : ℕ) : 0 ≤ bundle (account n) j ∧
    bundle (account n) j ≤ ((168*n / (168*j+24) : ℕ):ℝ)^2 := by
  rw [bundle_log]
  constructor
  · refine sum_nonneg fun d hd => ?_
    rw [bundle_gate]
    split
    · exact atom_nonneg (mem_Ioc.mp hd).1
    · exact le_rfl
  · refine le_trans ?_ (B_bounds (168*n/(168*j+24))).2
    rw [B_expand _ _ (by omega)]
    refine sum_le_sum fun d hd => ?_
    have hp := atom_nonneg (mem_Ioc.mp hd).1
    rw [bundle_gate]
    unfold saved
    split_ifs <;> first | omega | exact le_rfl

end MeasureScout.Savings
