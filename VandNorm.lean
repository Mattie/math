module

public import Attained
public import Scores
public import Mathlib.Data.Nat.ModEq

@[expose] public section

namespace Multiplicity
open Finset
variable {p n a t L : ℕ} [hp : Fact p.Prime] {α : ℝ}

noncomputable def cost (p : ℕ) (e : Fin n → ℕ) (a : ℕ) : ℕ :=
  ∑ i, padicValNat p (a-e i)

theorem norm_diff (p : ℕ) [hp : Fact p.Prime] {i a : ℕ} (hi : i < a) :
    ‖(i:PadicComplex p) - a‖ = (p:ℝ) ^ (-(padicValNat p (a-i) : ℝ)) := by
  rw [norm_sub_rev, ← Nat.cast_sub hi.le]
  have hn : a-i ≠ 0 := by omega
  have h : ‖((a-i:ℕ) : PadicComplex p)‖ = ‖((a-i:ℕ) : ℚ_[p])‖ := by
    simpa using PadicComplex.norm_extends' p ((a-i:ℕ) : ℚ_[p])
  rw [h, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hn), Padic.valuation_natCast,
      zpow_neg, zpow_natCast, Real.rpow_neg (by positivity), Real.rpow_natCast]

theorem vand_weight (p : ℕ) [hp : Fact p.Prime] (α : ℝ) (e : Fin n → ℕ) (ha : ∀ i, e i < a) :
    ‖vand (PadicComplex p) (Fin.cons a e)‖ * ((p:ℝ)^α)^a =
      ‖vand (PadicComplex p) e‖ * (p:ℝ) ^ (α*a - cost p e a) := by
  have h0 : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  rw [vand_cons, norm_mul, norm_prod]
  simp_rw [fun i => norm_diff p (ha i)]
  rw [← Real.rpow_sum_of_pos h0, Finset.sum_neg_distrib, ← Nat.cast_sum, ← Real.rpow_mul_natCast
    h0.le, mul_comm _ ‖vand _ _‖, mul_assoc, ← Real.rpow_add h0, neg_add_eq_sub]
  rfl

theorem cost_cap (p : ℕ) [Fact p.Prime] (e : Fin n → ℕ) (ha : ∀ i, e i < a)
    (hsep : ∀ i, e i % p^L ≠ a % p^L) : cost p e a ≤ n * L := by
  have h (i : Fin n) : padicValNat p (a-e i) ≤ L := by
    by_contra! h
    have hd : p^L ∣ a-e i := dvd_trans (pow_dvd_pow p h.le) pow_padicValNat_dvd
    exact hsep i ((Nat.modEq_iff_dvd' (ha i).le).mpr hd)
  simpa [cost] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

theorem cost_lower (p : ℕ) (e : Fin n → ℕ) (i : Fin n) (t : ℕ) :
    padicValNat p (t-e i) ≤ cost p e t :=
  Finset.single_le_sum (f := fun j => padicValNat p (t-e j)) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem cost_witness (e : Fin n → ℕ) (he : Function.Injective e)
    (ha : ∀ i, e i < a) (hat : a < t) {k : ℕ}
    (hs : a + (∑ i, e i) = k + tri (n+1))
    (hd : α * (t - (a:ℝ)) + cost p e a < cost p e t) :
    k ∈ attainable p (n+1) α t := by
  apply two_attained e hat hs
  rw [vand_weight p α e (fun i => (ha i).trans hat), vand_weight p α e ha]
  apply mul_lt_mul_of_pos_left _ (norm_pos_iff.mpr (vand_ne _ he))
  exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hp.out.one_lt) (by linarith)

end Multiplicity
