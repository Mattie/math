module

public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
Counting prime factors after reduction. The fixed cutoff K is chosen after
the desired loss, independently of the two exponents. The finitely many
compressed integrals are handled separately, before counting.
-/

noncomputable section
namespace PiBudget
open Filter Finset Real
open scoped Nat

theorem carry_dvd {A B p : ℕ} (hp : p.Prime) (h : p ≤ A%p + B%p) :
    p ∣ (A+B).choose B := by
  let _ : Fact (p.Prime) := ⟨hp⟩
  apply (dvd_iff_multiplicity_ne_zero (Nat.choose_ne_zero (by omega : B ≤ A+B))).mpr
  rw [multiplicity_choose' (show Nat.log p (A+B) < Nat.log p (A+B) + 2 by omega)]
  apply Finset.card_ne_zero.mpr
  exact ⟨1, by simp [Finset.mem_Ico, add_comm (A%p) (B%p)] at h ⊢; omega⟩

/-- Strip exactly the known power, not the entire even part. -/
theorem collect {A b q K : ℕ} (hb : 0 < b) (hq : 0 < q)
    (h₂ : 2^(b-2-Nat.log 2 b) ∣ q)
    (hp : ∀ p : ℕ, p.Prime → p ≤ A+2*b → (A+2*b)/K < p →
      A%p + (2*b)%p < p → p ∣ q)
    (hK : 2 ≤ (A+2*b)/K) :
    2^b * primorial (A+2*b) ≤
      4 * (A+2*b) * primorial ((A+2*b)/K) * (A+2*b).choose (2*b) * q := by
  let L := A+2*b
  let h := b-2-Nat.log 2 b
  obtain ⟨r, hr⟩ := h₂
  have hrr : q = 2^h*r := hr
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun he => by simp [he] at hr; omega
  have hc : 0 < L.choose (2*b) := Nat.choose_pos (by dsimp [L]; omega)
  have hpr : primorial L ∣ primorial (L/K) * L.choose (2*b) * r := by
    rw [primorial]
    apply Finset.prod_primes_dvd _ (fun p hmem => (mem_filter.mp hmem).2.prime)
    intro p hmem
    obtain ⟨hlt, hprime⟩ := mem_filter.mp hmem
    have hle : p ≤ L := Nat.lt_succ_iff.mp (mem_range.mp hlt)
    by_cases hsmall : p ≤ L/K
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hprime.dvd_primorial_iff.mpr hsmall) _) _
    have hbig := lt_of_not_ge hsmall
    by_cases hcarry : p ≤ A%p + (2*b)%p
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (carry_dvd hprime hcarry) _) _
    have hd := hp p hprime hle hbig (lt_of_not_ge hcarry)
    rw [hrr] at hd
    have hne : ¬ p ∣ 2^h := fun H => by
      have hd2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) (hprime.dvd_of_dvd_pow H)
      dsimp [L] at hbig
      omega
    exact dvd_mul_of_dvd_right ((hprime.dvd_mul.mp hd).resolve_left hne) _
  have ht : primorial L ≤ primorial (L/K) * L.choose (2*b) * r :=
    Nat.le_of_dvd (mul_pos (mul_pos (primorial_pos _) hc) hr0) hpr
  have hpow : 2^b ≤ 4 * L * 2^h := by
    calc
      2^b ≤ 2^(2 + Nat.log 2 b + h) := by
        apply Nat.pow_le_pow_right (by decide)
        dsimp [h]
        omega
      _ = 4 * 2^(Nat.log 2 b) * 2^h := by rw [pow_add, pow_add]; norm_num
      _ ≤ 4 * L * 2^h := by
        have hh := (Nat.pow_log_le_self 2 hb.ne').trans (show b ≤ L by dsimp [L]; omega)
        gcongr
  change 2^b * primorial L ≤ 4 * L * primorial (L/K) * L.choose (2*b) * q
  rw [hrr]
  exact (Nat.mul_le_mul hpow ht).trans_eq (by ring)

theorem linear_le_exp {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, 4 * (n:ℝ) ≤ exp ((n:ℝ) * a) := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_exp_iff.mpr ha)
  filter_upwards [ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/4)] with n hn
  rw [pow_one, ← exp_natCast_mul, div_lt_iff₀ (exp_pos _)] at hn
  linarith

theorem prime_cost {ε : ℝ} (he : 0 < ε) {K : ℕ} (hk : 6 < ε * K) :
    ∀ᶠ L : ℕ in atTop, exp ((L:ℝ) - ε*L) * (4*L) * (primorial (L/K) : ℝ) ≤
      (primorial L : ℝ) := by
  have hk0 : (0:ℝ) < K := pos_of_mul_pos_right (by linarith : 0 < ε * K) he.le
  have ht := Nat.tendsto_log_primorial_div_atTop.eventually_const_lt
    (by linarith : 1 - ε/3 < 1)
  filter_upwards [ht, linear_le_exp (show 0 < ε/3 by positivity),
    eventually_gt_atTop 0] with L hL hlin hpos
  have hreal : 0 < (L:ℝ) := by exact_mod_cast hpos
  have ht' : exp ((1 - ε/3) * L) ≤ (primorial L : ℝ) := by
    apply (Real.le_log_iff_exp_le (Nat.cast_pos.mpr (primorial_pos _))).mp
    exact ((lt_div_iff₀ hreal).mp hL).le
  have hd : (primorial (L/K) : ℝ) ≤ exp ((L:ℝ) * (ε/3)) := by
    have hdiv : ((L/K : ℕ) : ℝ) * (K:ℝ) ≤ L := by exact_mod_cast Nat.div_mul_le_self L K
    have hsmall : ((L/K : ℕ) : ℝ) * 2 ≤ (L:ℝ) * (ε/3) := by
      have hv := mul_le_mul_of_nonneg_left hk.le (Nat.cast_nonneg (L/K) : (0:ℝ) ≤ _)
      have hu := mul_le_mul_of_nonneg_left hdiv he.le
      linarith
    calc
      _ ≤ (4 : ℝ)^(L/K) := by exact_mod_cast primorial_le_four_pow (L/K)
      _ ≤ (exp 2)^(L/K) := by
        apply pow_le_pow_left₀ (by norm_num)
        rw [show (2:ℝ) = (2:ℕ)*1 by norm_num, exp_natCast_mul]
        nlinarith [exp_one_gt_two]
      _ ≤ _ := by rw [← exp_natCast_mul]; exact Real.exp_le_exp.mpr hsmall
  calc
    _ ≤ exp ((L:ℝ) - ε*L) * exp (L * (ε/3)) * exp (L * (ε/3)) := by
      have := primorial_pos (L/K)
      gcongr
    _ = exp ((1 - ε/3)*L) := by rw [← exp_add, ← exp_add]; congr 1; ring
    _ ≤ _ := ht'

/-- Primes above L/K that do not divide the binomial coefficient must be
accounted for in the reduced denominator. -/
theorem arithmetic {ε : ℝ} (he : 0 < ε) {K : ℕ} (hk : 6 < ε * K) :
    ∀ᶠ L : ℕ in atTop, ∀ A b q : ℕ, A+2*b = L → 0 < b → 0 < q →
      2^(b-2-Nat.log 2 b) ∣ q →
      (∀ p : ℕ, p.Prime → p ≤ L → L/K < p → A%p + (2*b)%p < p → p ∣ q) →
      exp ((L:ℝ) - ε*L) ≤ (q:ℝ) * (L.choose (2*b) : ℝ) / 2^b := by
  have hkp : 0 < K := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hk; linarith
  filter_upwards [prime_cost he hk, eventually_ge_atTop (2*K)] with L hc hbig
  intro A b q hL hb hq h₂ hp
  subst L
  have hK : 2 ≤ (A+2*b)/K := (Nat.le_div_iff_mul_le hkp).mpr hbig
  have hcol := collect hb hq h₂ hp hK
  let L := A+2*b
  have hP : 0 < (primorial (L/K):ℝ) := Nat.cast_pos.mpr (primorial_pos _)
  have hpos : 0 < (L:ℝ) := Nat.cast_pos.mpr (by dsimp [L]; omega)
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 2^b)]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 4*L*(primorial (L/K):ℝ) by positivity)
  calc
    _ = 2^b * (exp ((L:ℝ)-ε*L) * (4*L) * (primorial (L/K):ℝ)) := by dsimp [L]; ring
    _ ≤ 2^b * (primorial L:ℝ) := by gcongr
    _ ≤ 4 * (L:ℝ) * (primorial (L/K):ℝ) * (L.choose (2*b):ℝ) * q := by
      exact_mod_cast hcol
    _ = _ := by dsimp [L]; ring

end PiBudget
