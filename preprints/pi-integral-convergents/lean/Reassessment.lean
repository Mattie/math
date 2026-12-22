module

public import Backhouse
public import Budget
public import dyadic.Parity
public import odd.Cartier
public import review.Sign

@[expose] public section

/-!
Uniform exponential failure for every constant-remainder row with B>0.
All arithmetic uses the actual numerator and positive denominator returned by ℚ.
There is no assertion here about the nearest numerator at those denominators.
-/

noncomputable section
namespace PiFractions
open Polynomial Finset Filter Real

theorem compressed_neg {a b : ℕ} (hab : 0 < a+b) :
    PiIntegral.compressedIntegral a b < 0 := by
  have hh := PiSign.coefficientIntegral_neg hab (PiIntegral.linearLift_degree a b)
    (PiIntegral.smallQuotient_identity a b)
  unfold PiIntegral.compressedIntegral PiIntegral.coefficientIntegral
  exact div_neg_of_neg_of_pos hh (by positivity)

private def exceptionBound (K : ℕ) :=
  K + 2 + ∑ i ∈ range K, ∑ j ∈ range K, (PiIntegral.compressedIntegral i j).num.natAbs

private theorem exception_le {a b K : ℕ} (ha : a < K) (hb : b < K) :
    (PiIntegral.compressedIntegral a b).num.natAbs ≤ exceptionBound K := by
  unfold exceptionBound
  have hin (i : ℕ) : (PiIntegral.compressedIntegral i b).num.natAbs ≤
      ∑ j ∈ range K, (PiIntegral.compressedIntegral i j).num.natAbs :=
    single_le_sum (f := fun j => (PiIntegral.compressedIntegral i j).num.natAbs)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr hb)
  exact (hin a).trans ((single_le_sum (f := fun i =>
    ∑ j ∈ range K, (PiIntegral.compressedIntegral i j).num.natAbs)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr ha)).trans (Nat.le_add_left _ _))

private theorem to_nat_dvd {p : ℕ} {z : ℤ} (h : (p : ℤ) ∣ z) : p ∣ z.natAbs := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨k.natAbs, by rw [Int.natAbs_mul, Int.natAbs_natCast]⟩

private theorem capture_large {A b K p : ℕ} (hk : 0 < K)
    (hL : exceptionBound K ≤ (A+2*b)/K)
    (hp : p.Prime) (hlo : (A+2*b)/K < p) (hhi : p ≤ A+2*b)
    (hn : A%p+(2*b)%p < p)
    (S : ℤ[X]) (c : ℤ) (hS : X^A * (1-X)^(2*b) = (1+X^2)*S + C c) :
    p ∣ (fraction (A+2*b) S.coeff c).den := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hbig : K+2 < p := (show K+2 ≤ exceptionBound K from Nat.le_add_right _ _).trans_lt
    (hL.trans_lt hlo)
  have hprod : A+2*b < p*K := (Nat.div_lt_iff_lt_mul hk).mp hlo
  have hs : A+2*b < p*p := hprod.trans_le (Nat.mul_le_mul_left _ (by omega))
  have hc : ¬ (p : ℤ) ∣ c := by
    intro h
    have hd := to_nat_dvd h
    have hc' := (PiDyadicParity.quotient_unique (PiDyadicParity.parity_of_identity S c hS)
      S c hS).2
    rw [hc', PiDyadicParity.residue_abs] at hd
    have hle := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow hd)
    omega
  have hS' : (1+X^2)*S = X^A*(1-X)^(2*b) - C c := by rw [hS, add_sub_cancel_right]
  apply (PiIntegral.denominator_iff (hp.odd_of_ne_two (by omega)) hn hs hc hS').mpr
  have ha : A/p < K := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by rw [mul_comm]; omega)
  have hb : (2*b)/p < K := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by rw [mul_comm K p]; omega)
  have hab : 0 < A/p + (2*b)/p := by
    by_contra! h
    have h1 := (Nat.div_lt_iff_lt_mul hp.pos).mp (show A/p < 1 from
      Nat.lt_succ_of_le ((Nat.le_add_right _ _).trans h))
    have h2 := (Nat.div_lt_iff_lt_mul hp.pos).mp (show (2*b)/p < 1 from
      Nat.lt_succ_of_le ((Nat.le_add_left _ _).trans h))
    rw [one_mul] at h1 h2
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hn
    omega
  intro hd
  have hz := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr (compressed_neg hab).ne)
  have hle := Nat.le_of_dvd (Nat.pos_iff_ne_zero.mpr hz) (to_nat_dvd hd)
  exact ((hle.trans (exception_le ha hb)).trans hL).not_gt hlo

/-- Uniformly in both exponents, with the true reduced denominator. -/
theorem denominator_budget {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ (A b : ℕ) (S : ℤ[X]) (c : ℤ),
      A+2*b = L → 0 < b → X^A*(1-X)^(2*b) = (1+X^2)*S + C c →
      exp ((L:ℝ) - ε*L) ≤
        ((fraction L S.coeff c).den : ℝ) * (L.choose (2*b) : ℝ) / 2^b := by
  obtain ⟨K,hK⟩ := exists_nat_gt (6/ε)
  have hk : 6 < ε * (K:ℝ) := by simpa [mul_comm] using (div_lt_iff₀ he).mp hK
  have hk0 : 0 < K := Nat.cast_pos (α := ℝ) |>.mp ((by positivity : 0 < 6/ε).trans hK)
  filter_upwards [PiBudget.arithmetic he hk, eventually_ge_atTop (exceptionBound K * K)]
    with L ha hL
  intro A b S c heq hb hS
  subst L
  have hh := PiDyadicParity.power_dvd_denominator (PiDyadicParity.parity_of_identity S c hS)
    hb S c hS
  refine ha A b (fraction (A+2*b) S.coeff c).den rfl hb (Rat.den_pos _) hh ?_
  intro p hp hhi hlo hn
  exact capture_large hk0 ((Nat.le_div_iff_mul_le hk0).mpr hL) hp hlo hhi hn S c hS

theorem bound_even {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, ∀ (A b : ℕ) (S : ℤ[X]) (c : ℤ),
      A+2*b = L → 0 < b → X^A*(1-X)^(2*b) = (1+X^2)*S + C c →
      let r := fraction L S.coeff c
      exp ((gap - δ)*L) ≤ (r.den : ℝ)^2 * |π - (r : ℝ)| := by
  filter_upwards [denominator_budget (show 0 < δ/4 by positivity),
    PiBudget.linear_le_exp (show 0 < δ/2 by positivity), eventually_ge_atTop 1] with L ha hl hL
  intro A b S c he hb hS
  subst L
  have hp : DividesOut A b S.coeff c := PiDyadicParity.evaluate_identity hb S c hS
  have hc := PiDyadicParity.constant_abs (R := ℝ) S c hS
  refine le_trans ?_ (normalized_bound hp hc (ha A b S c rfl hb hS))
  let N := ((A+2*b:ℕ) : ℝ)
  have hn : 1 ≤ N := by dsimp [N]; exact_mod_cast hL
  have hs : N+1 ≤ 2 * exp (N * (δ/2)) := by change 4*N ≤ exp (N * (δ/2)) at hl; linarith
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ exp ((gap-δ)*N) * (2 * exp (N * (δ/2))) :=
      mul_le_mul_of_nonneg_left hs (exp_pos _).le
    _ = 2 * exp (gap*N - 2*(δ/4*N)) := by
      rw [mul_left_comm, ← exp_add]
      congr 2
      ring

/-- All integer polynomial quotients with constant remainder, including drifting ratios.
This is a uniform lower bound for the rational produced by division. -/
theorem all_rows {δ : ℝ} (hd : 0 < δ) :
    ∃ L₀ : ℕ, ∀ (A B : ℕ) (S : ℤ[X]) (c : ℤ), L₀ ≤ A+B → 0 < B →
      X^A*(1-X)^B = (1+X^2)*S + C c →
      let r := fraction (A+B) S.coeff c
      exp ((gap - δ)*((A+B:ℕ) : ℝ)) ≤ (r.den : ℝ)^2 * |π - (r : ℝ)| := by
  obtain ⟨L₀,h₀⟩ := eventually_atTop.mp (bound_even hd)
  refine ⟨L₀, fun A B S c hl hB hS => ?_⟩
  have h := ((PiDyadicParity.constant_remainder_iff A B).mp ⟨S,c,hS⟩).1
  exact h₀ _ hl A (B/2) S c (by omega) (by omega) (by rwa [show 2*(B/2) = B by omega])

/-- No asymptotic or arithmetic hypotheses. This stronger bound implies divergence. -/
theorem exponential_obstruction :
    ∃ L₀ : ℕ, ∀ (A B : ℕ) (S : ℤ[X]) (c : ℤ), L₀ ≤ A+B → 0 < B →
      X^A*(1-X)^B = (1+X^2)*S + C c →
      let r := fraction (A+B) S.coeff c
      exp (((A+B:ℕ) : ℝ)/12) ≤ (r.den : ℝ)^2 * |π - (r : ℝ)| := by
  simpa only [sub_sub_cancel, one_div, ← div_eq_inv_mul] using
    all_rows (sub_pos.mpr gap_lower)

end PiFractions
