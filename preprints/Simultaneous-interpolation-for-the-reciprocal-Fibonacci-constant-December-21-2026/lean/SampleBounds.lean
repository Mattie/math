module

public import SampleWindow
public import SampleMultiplier

@[expose] public section

noncomputable section
namespace FibonacciSample
open Filter Finset Topology FibonacciMass FibonacciPrimary
open FibonacciSpacing.Numeric

def firstRank (p : ℕ) : ℕ := by
  classical
  exact if h : ∃ d : ℕ, 0 < d ∧ p ∣ Nat.fib d then Nat.find h else 0

theorem firstRank_eq {p d : ℕ} (hd : 0 < d) (hp : p ∈ newPrimes d) :
    firstRank p = d := by
  have hh := new_exponent hd hp
  have he : ∃ d : ℕ, 0 < d ∧ p ∣ Nat.fib d := ⟨d,hd,hh.2.1⟩
  unfold firstRank
  rw [dite_eq_left he]
  apply le_antisymm (Nat.find_min' he ⟨hd,hh.2.1⟩)
  by_contra! h
  have hm := Nat.find_spec he
  exact hh.2.2.1 _ hm.1 h hm.2

theorem eventually_no_small_prime (B : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ p ∈ newPrimes d, B < p := by
  let D := (range (B+1)).sup firstRank
  filter_upwards [eventually_gt_atTop D] with d hd p hp
  have hd0 : 0 < d := by omega
  have he := firstRank_eq hd0 hp
  by_contra! h
  have hm : p ∈ range (B+1) := mem_range.mpr (by omega)
  have hle : firstRank p ≤ D := le_sup hm
  omega

theorem rank_linear_lower {r : Row} (hr : r.Valid) {n d : ℕ} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hd : d ∈ rowRanks r n q) :
    (n:ℝ)*(r.lo:ℝ) < (d:ℝ) :=
  (mul_le_mul_of_nonneg_left (loAt_ge hr hq0 hq1) (Nat.cast_nonneg n)).trans_lt
    (mem_innerRanks (rowEndpoints hr hq0 hq1).1 hd).1

theorem row_prime_large {r : Row} (hr : r.Valid) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℝ, 0 ≤ q → q ≤ 1 → ∀ d ∈ rowRanks r n q,
      ∀ p ∈ newPrimes d, B < p := by
  obtain ⟨D,hD⟩ := eventually_atTop.mp (eventually_no_small_prime B)
  have hlo : 0 < (r.lo:ℝ) := by exact_mod_cast lo_pos hr
  obtain ⟨N,hN⟩ := exists_nat_gt ((D:ℝ)/(r.lo:ℝ))
  filter_upwards [eventually_ge_atTop N] with n hn q hq0 hq1 d hd p hp
  have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hw := ((div_lt_iff₀ hlo).mp hN).trans_le (mul_le_mul_of_nonneg_right hn' hlo.le)
  have hlt : (D:ℝ) < d := hw.trans (rank_linear_lower hr hq0 hq1 hd)
  have hlt' : D ≤ d := by exact_mod_cast hlt.le
  exact hD d hlt' p hp

theorem otherEnd_even {r : Row} {m d : ℕ} (hm : Even m) : Even (otherEnd r m d) := by
  apply even_iff_two_dvd.mpr
  unfold otherEnd
  exact dvd_sub (by exact_mod_cast hm.two_dvd)
    (by rw [mul_left_comm]; exact dvd_mul_right _ _)

theorem sample_in_window {r : Row} (hr : r.Valid) :
    ∃ B : ℕ, ∀ᶠ n : ℕ in atTop, ∀ q : ℝ, 0 ≤ q → q ≤ 1 → ∀ d ∈ rowRanks r n q,
      ∀ m : ℕ, sample q = (m:ℝ)/(n:ℝ) →
        0 < otherEnd r m d ∧ 14*m+1 ≤ B*d ∧
        14*(otherEnd r m d).toNat+1 ≤ B*d ∧ ∀ p ∈ newPrimes d, B < p := by
  have hlo : 0 < (r.lo:ℝ) := by exact_mod_cast lo_pos hr
  have hc : 0 < (r.center:ℝ) := by exact_mod_cast r.center_pos hr
  let C := ((g:ℝ)+(r.mode.cutoff:ℝ))/(r.center:ℝ)
  have hcoef : 0 ≤ (r.center:ℝ)*C := by
    have hC := (rowEndpoints hr (q:=0) (by norm_num) (by norm_num))
    exact mul_nonneg hc.le (hC.1.trans (hC.2.1.trans hC.2.2))
  obtain ⟨B,hB⟩ := exists_nat_gt ((14*(max (g:ℝ) ((r.center:ℝ)*C)+4)+1)/(r.lo:ℝ))
  obtain ⟨N,hN⟩ := exists_nat_gt (4/((r.center:ℝ)*(r.lo:ℝ)))
  refine ⟨B, ?_⟩
  filter_upwards [row_prime_large hr B, eventually_ge_atTop N, eventually_gt_atTop (0:ℕ)]
    with n hn hnN hn0 q hq0 hq1 d hd m hm
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn0
  have hnd := rank_linear_lower hr hq0 hq1 hd
  obtain ⟨hL,_,hU⟩ := rowEndpoints hr hq0 hq1
  have hdUp := (mem_innerRanks hL hd).2.1.trans_le
    (mul_le_mul_of_nonneg_left hU hn'.le)
  have hpos : 0 < (r.center:ℝ)*(r.lo:ℝ) := mul_pos hc hlo
  have hN' : (N:ℝ) ≤ n := by exact_mod_cast hnN
  have hcross : 4 < crossing r d := by
    have h1 := ((div_lt_iff₀ hpos).mp hN).trans_le
      (mul_le_mul_of_nonneg_right hN' hpos.le)
    have h2 := mul_lt_mul_of_pos_left hnd hc
    unfold crossing
    nlinarith
  have hs : 0 < (remainder r m d:ℝ)/(r.mode.slope:ℝ) :=
    (center_interval hr hq0 hq1 hn0 hm hd).1
  have hEnd := otherEnd_bounds hs.le
  have hsgn : (r.mode.sign:ℝ)=1 ∨ (r.mode.sign:ℝ)=-1 := by
    cases he : r.mode.positive <;> norm_num [Mode.sign,he]
  have hPos : (0:ℝ) < (otherEnd r m d:ℝ) := by
    rcases hsgn with he|he <;> rw [he] at hEnd <;> linarith [hEnd.1,hEnd.2]
  have hPos' : 0 < otherEnd r m d := by exact_mod_cast hPos
  have hstop : (otherEnd r m d:ℝ) ≤ crossing r d+4 := by
    rcases hsgn with he|he <;> rw [he] at hEnd <;> linarith [hEnd.1,hEnd.2]
  have hm' : (m:ℝ) ≤ (g:ℝ)*(n:ℝ) := by
    have hfg : (f:ℝ) ≤ (g:ℝ) := by norm_num [f,l,g,FibonacciSpacing.Numeric.r]
    have hh : sample q ≤ (g:ℝ) := by
      unfold sample
      nlinarith [mul_nonneg (show 0 ≤ 1-q by linarith) (sub_nonneg.mpr hfg)]
    rw [hm] at hh
    exact (div_le_iff₀ hn').mp hh
  let U := max (g:ℝ) ((r.center:ℝ)*C)+4
  have hu1 : (m:ℝ) ≤ U*(n:ℝ) := by
    have hh : (g:ℝ) ≤ U := le_trans (le_max_left _ _) (by unfold U; linarith)
    exact hm'.trans (mul_le_mul_of_nonneg_right hh hn'.le)
  have hu2 : ((otherEnd r m d).toNat:ℝ) ≤ U*(n:ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hPos'.le]
    have hh := mul_le_mul_of_nonneg_left hdUp.le hc.le
    have hmax := mul_le_mul_of_nonneg_right (le_max_right (g:ℝ) ((r.center:ℝ)*C)) hn'.le
    unfold crossing at hstop
    unfold U
    nlinarith
  have hBd : (14*U+1)*(n:ℝ) ≤ (B:ℝ)*(d:ℝ) := by
    have hB' := (div_lt_iff₀ hlo).mp hB
    have hh := mul_le_mul_of_nonneg_right hB'.le hn'.le
    have hs := mul_le_mul_of_nonneg_left hnd.le (Nat.cast_nonneg (α:=ℝ) B)
    unfold U
    nlinarith
  have hmB : 14*m+1 ≤ B*d := by exact_mod_cast (show 14*(m:ℝ)+1 ≤ (B:ℝ)*d by nlinarith)
  have heB : 14*(otherEnd r m d).toNat+1 ≤ B*d := by
    exact_mod_cast (show 14*((otherEnd r m d).toNat:ℝ)+1 ≤ (B:ℝ)*d by nlinarith)
  exact ⟨hPos',hmB,heB,hn q hq0 hq1 d hd⟩

end FibonacciSample
