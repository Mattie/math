module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # The logarithmic upper envelope at a fixed finite extension -/

namespace Expo.Envelope

open Filter

variable {p f e : ℕ}

private theorem logb_nat_pow (hp : p.Prime) (a : ℕ) :
    Real.logb p ((p : ℝ) ^ a) = (a : ℝ) := by
  rw [Real.logb_pow, Real.logb_self_eq_one (Nat.one_lt_cast.mpr hp.one_lt), mul_one]

/-- Rounding up the base-`p` logarithm costs less than one. -/
private theorem eventual_upper (hp : p.Prime) (Z : ℕ → ℕ)
    (hu : ∀ n : ℕ, 2 ≤ n → Z n < p ^ f * (n + e * Nat.clog p n - 1))
    (r : ℝ) (hr : (e : ℝ) < r) :
    ∀ᶠ n : ℕ in atTop, ((Z n : ℝ) / (p : ℝ)^f - (n : ℝ)) / Real.logb p n ≤ r := by
  have hp' : 1 < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have hq : 0 < (p : ℝ)^f := pow_pos (zero_lt_one.trans hp') _
  have ht : Tendsto (fun n : ℕ => Real.logb p n) atTop atTop :=
    (Real.tendsto_logb_atTop hp').comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,
    ht.eventually (eventually_ge_atTop ((e : ℝ) / (r - e)))] with n hn hlog
  have hpos := Real.logb_pos hp' (Nat.one_lt_cast.mpr (show 1 < n from hn))
  have hz : Z n ≤ p ^ f * (n + e * Nat.clog p n) :=
    (hu n hn).le.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hratio : (Z n : ℝ) / (p : ℝ)^f ≤ (n : ℝ) + e * (Nat.clog p n : ℝ) := by
    apply (div_le_iff₀ hq).mpr
    rw [mul_comm]
    exact_mod_cast hz
  have hceil : (Nat.clog p n : ℝ) < Real.logb p n + 1 := by
    rw [← Real.natCeil_logb_natCast]
    exact Nat.ceil_lt_add_one hpos.le
  apply (div_le_iff₀ hpos).mpr
  have herr := (div_le_iff₀ (sub_pos.mpr hr)).mp hlog
  linarith only [hratio, herr, mul_le_mul_of_nonneg_left hceil.le (Nat.cast_nonneg e : (0 : ℝ) ≤ e)]

/-- For any fixed slope below `e`, use `b = 2k` and `a = b + ck + 2`, with
`c` fixed first. The estimate on `2^(2k)` ensures the lower bound applies. -/
private theorem arbitrarily_large_lower (hp : p.Prime) (he : 1 ≤ e) (hf : 1 ≤ f)
    (Z : ℕ → ℕ)
    (hl : ∀ a b : ℕ, b + 2 ≤ a → e * (a - b - 2) ≤ p ^ b →
      p ^ (a + f) ≤ Z (p ^ a - e * (a - b - 2) + f + 1))
    (r : ℝ) (hr₀ : 0 ≤ r) (hr : r < e) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ r < ((Z n : ℝ) / (p : ℝ)^f - (n : ℝ)) / Real.logb p n := by
  have hp' : 1 < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have hq : 0 < (p : ℝ)^f := pow_pos (zero_lt_one.trans hp') _
  obtain ⟨c, hc⟩ := exists_nat_gt ((4 * r + f + 1) / ((e : ℝ) - r))
  have hgap : 4 * r + f + 1 < (c : ℝ) * ((e : ℝ) - r) :=
    (div_lt_iff₀ (sub_pos.mpr hr)).mp hc
  have hcpos : 0 < c := by
    by_contra! h
    have hc0 : c = 0 := by omega
    rw [hc0, Nat.cast_zero, zero_mul] at hgap
    linarith [Nat.cast_nonneg (α := ℝ) f]
  let k := N + e*c + f + 1
  let b := 2*k
  let a := b + c*k + 2
  let t := e * (c*k)
  have hk : 1 ≤ k := by unfold k; omega
  have hek : e*c ≤ k := by unfold k; omega
  have htk : k ≤ t := by
    unfold t
    rw [← mul_assoc]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos he hcpos)
  have htb : t ≤ p ^ b := by
    calc
      t = (e*c)*k := (mul_assoc _ _ _).symm
      _ ≤ k*k := Nat.mul_le_mul_right k hek
      _ ≤ 2*k^2+1 := by nlinarith
      _ ≤ 2^(2*k) := Nat.two_mul_sq_add_one_le_two_pow_two_mul k
      _ ≤ p^b := Nat.pow_le_pow_left hp.two_le b
  have hba : b + 2 ≤ a := by unfold a; omega
  have hsub : a - b - 2 = c*k := by unfold a; omega
  have hpow : 2 * p^b ≤ p^a := by
    calc
      2 * p^b ≤ p * p^b := Nat.mul_le_mul_right _ hp.two_le
      _ = p^(b+1) := (pow_succ' _ _).symm
      _ ≤ p^a := Nat.pow_le_pow_right hp.pos (by omega)
  let n := p ^ a - t + f + 1
  have hn : N ≤ n := by
    have : N ≤ k := by unfold k; omega
    unfold n
    omega
  have hn₁ : 1 < n := by unfold n; omega
  have hnp : n ≤ p^a := by
    have : f + 1 ≤ k := by unfold k; omega
    unfold n
    omega
  have hz : p ^ (a+f) ≤ Z n := by
    have hs : e * (a - b - 2) ≤ p ^ b := by rw [hsub]; exact htb
    simpa only [hsub] using hl a b hba hs
  have hz' : (p : ℝ)^a ≤ (Z n : ℝ) / (p : ℝ)^f := by
    apply (le_div_iff₀ hq).mpr
    rw [← pow_add]
    exact_mod_cast hz
  have heq : (n : ℝ) + (e : ℝ) * ((c : ℝ) * (k : ℝ)) =
      (p : ℝ)^a + (f : ℝ) + 1 := by
    have hnat : n + e * (c*k) = p^a + f + 1 := by
      change n + t = _
      unfold n
      omega
    exact_mod_cast hnat
  have hn' : 1 < (n : ℝ) := Nat.one_lt_cast.mpr hn₁
  have hlog : Real.logb p n ≤ (a : ℝ) :=
    (Real.logb_le_logb_of_le hp' (zero_lt_one.trans hn')
      (show (n : ℝ) ≤ (p : ℝ)^a by exact_mod_cast hnp)).trans_eq (logb_nat_pow hp a)
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hsize : r * (a : ℝ) + f + 1 < (e : ℝ) * ((c : ℝ) * (k : ℝ)) := by
    unfold a b
    push_cast
    have h1 := mul_lt_mul_of_pos_right hgap (zero_lt_one.trans_le hk')
    have h2 := mul_le_mul_of_nonneg_left hk'
      (show 0 ≤ 2*r + f + 1 by linarith [Nat.cast_nonneg (α := ℝ) f])
    linarith only [h1, h2]
  refine ⟨n, hn, (lt_div_iff₀ (Real.logb_pos hp' hn')).mpr ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hlog hr₀, hsize, hz', heq]

/-- The upper estimate and the family of witnesses give the exact logarithmic limsup. -/
theorem sharp {p f e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hf : 1 ≤ f) (Z : ℕ → ℕ)
    (hu : ∀ n : ℕ, 2 ≤ n → Z n < p ^ f * (n + e * Nat.clog p n - 1))
    (hl : ∀ a b : ℕ, b + 2 ≤ a → e * (a - b - 2) ≤ p ^ b →
      p ^ (a + f) ≤ Z (p ^ a - e * (a - b - 2) + f + 1)) :
    Filter.limsup (fun n : ℕ =>
      ((Z n : ℝ) / (p : ℝ)^f - (n : ℝ)) / Real.logb p n) Filter.atTop = (e : ℝ) := by
  let S : Set ℝ := {r | ∀ᶠ n : ℕ in atTop,
    ((Z n : ℝ) / (p : ℝ)^f - (n : ℝ)) / Real.logb p n ≤ r}
  have hupper (r : ℝ) (hr : (e : ℝ) < r) : r ∈ S := eventual_upper hp Z hu r hr
  have hlower : (e : ℝ) ∈ lowerBounds S := by
    intro r hr
    by_contra! h
    obtain ⟨N, hN⟩ := eventually_atTop.1 hr
    have he' : (0 : ℝ) < e := Nat.cast_pos.mpr he
    obtain ⟨n, hn, hs⟩ := arbitrarily_large_lower hp he hf Z hl (max r 0)
      (le_max_right _ _) (max_lt h he') N
    exact (not_lt_of_ge (hN n hn)) ((le_max_left _ _).trans_lt hs)
  rw [Filter.limsup_eq]
  change sInf S = (e : ℝ)
  exact le_antisymm
    (le_of_forall_gt_imp_ge_of_dense fun r hr => csInf_le ⟨_, hlower⟩ (hupper r hr))
    (le_csInf ⟨_, hupper _ (lt_add_one _)⟩ hlower)

end Expo.Envelope
