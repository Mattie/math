import PiExchangeComplexity.DigitCounts
import PiExchangeComplexity.Optimize
import Mathlib.Data.Set.Card

/-! Arbitrarily selected dyadic bands, with a separate digit in each band.
The cell argument adapts Mick Darling's DigitCounts.lean, ebcafabf
(Apache-2.0), by reserving a final digit for the last edge of each cell. -/

namespace PiExchange
open Real Filter Finset

/-- Positions in [2^j, 2^(j+1)) where the digit differs from d. -/
noncomputable def bandErrors (b j d : ℕ) : ℕ :=
  ((Ico (2^j) (2^(j+1))).filter fun n => digit b n ≠ d).card

/-- Every complete 9r-digit cell in an unmarked band contains an error against any constant. -/
theorem unmarked_band (a b j d : ℕ) (hb : 2 ≤ b) (good : ¬ Marked a b (u a) j) :
    H a / 9 ≤ bandErrors b j d := by
  let r : ℕ := 2^(j-a)
  have rp : 0 < r := by unfold r; positivity
  have sc : H a*r = 2^j := by
    have ej : ell a ≤ j := le_of_not_gt fun h => good (.inl h)
    have h : H a ≤ 2^j := (D_large a).2.trans ((by omega : D a ≤ 8*D a).trans
      ((ell_spec a).trans (Nat.pow_le_pow_right (by decide) ej)))
    have le : a ≤ j := by
      by_contra! lt
      exact (Nat.pow_lt_pow_right (by decide : 1 < 2) lt).not_ge h
    unfold r H
    rw [← pow_add, Nat.add_sub_of_le le]
  let S := (Ico (2^j) (2^(j+1))).filter fun n => digit b n ≠ d
  have fit : H a / 9 * (9*r) ≤ 2^j := by
    rw [← sc, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hc : H a / 9 * ({j} : Finset ℕ).card ≤ S.card := by
    refine cells (2^(j+1)) _ {j} S (fun _ => 9*r) ?_ ?_ ?_
    · intro l hl
      rw [mem_singleton.mp hl]
      exact fit
    · intro l hl i hi
      have e := mem_singleton.mp hl
      subst l
      have endpt : (i+1)*(9*r) ≤ 2^j := (Nat.mul_le_mul_right _ hi).trans fit
      rw [Nat.succ_mul] at endpt
      let n := 2^j+i*(9*r)
      have nn : 2^j ≤ n := Nat.le_add_right _ _
      have nn' : n < 2*2^j := by unfold n; omega
      by_contra miss
      have all (k : ℕ) (hk : k ≤ 8*r) : digit b (n+k) = d := by
        by_contra ne
        apply miss
        have inside : n+k ∈ Ico (2^j) (2^(j+1)) := by
          rw [mem_Ico, pow_succ']
          unfold n
          omega
        exact ⟨n+k, mem_filter.mpr ⟨inside, ne⟩, Nat.le_add_right _ _,
          by rw [Nat.succ_mul]; unfold n; omega⟩
      apply good
      apply mark_of_constant a b j n r hb sc rp nn nn'
      intro k hk
      rw [all k hk.le, Nat.add_assoc, all (k+1) hk]
    · intro n hn
      exact (mem_Ico.mp (mem_filter.mp hn).1).2
  rw [card_singleton, mul_one] at hc
  exact hc

/-- The comparison digit may depend on the band. -/
def scarceBands (b T : ℕ) : Set ℕ := {j | ∃ d, bandErrors b j d < T}

/-- A bound on the number of exceptional bands throughout the infinite expansion. -/
theorem scarceBands_count (ex : Exclusion) (b T : ℕ) (hb : 2 ≤ b) (hT : 0 < T) :
    (scarceBands b T).Finite ∧ (scarceBands b T).ncard ≤
      241 * 409600 * (Nat.clog 2 (9*T) + 6)^2 * (18*T)^2 := by
  let a := Nat.clog 2 (9*T)
  have hlow : 9*T ≤ H a := Nat.le_pow_clog (by decide) _
  have hhigh : H a ≤ 18*T := by
    have hp : 0 < a := Nat.clog_pos (by decide) (by omega)
    have h : 2 ^ a.pred < 9*T := Nat.pow_pred_clog_lt_self (by decide) (by omega)
    calc
      H a = 2 ^ (a.pred + 1) := congrArg (fun k : ℕ => 2^k) (Nat.succ_pred_eq_of_pos hp).symm
      _ = 2 ^ a.pred * 2 := pow_succ ..
      _ ≤ 18*T := by omega
  have hu : u a ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast (show 1 ≤ H a from Hpos a))
  have hu0 : 0 ≤ u a := by unfold u; positivity
  have bound (S : Finset ℕ) (hs : ↑S ⊆ scarceBands b T) : S.card ≤ dim a * ell a := by
    apply markingBound ex a b hb _ hu0 hu
    intro j hj
    obtain ⟨d, hd⟩ := hs hj
    by_contra notMarked
    have := unmarked_band a b j d hb notMarked
    omega
  have fin : (scarceBands b T).Finite := by
    by_contra hi
    obtain ⟨S, hS, hc⟩ := Set.Infinite.exists_subset_card_eq hi (dim a * ell a + 1)
    exact (Nat.not_succ_le_self _) (hc ▸ bound S hS)
  refine ⟨fin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ fin]
  exact (bound fin.toFinset (fun _ h => fin.mem_toFinset.mp h)).trans
    ((loss_bound a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hhigh 2)))

/-- Any finite set of bands can be used instead of the first bands. -/
theorem finite_selected_bands (ex : Exclusion) (a b : ℕ) (hb : 2 ≤ b)
    (B : Finset ℕ) (d : ℕ → ℕ) :
    H a / 9 * (B.card - dim a * ell a) ≤ ∑ j ∈ B, bandErrors b j (d j) := by
  classical
  have hu : u a ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast (show 1 ≤ H a from Hpos a))
  have hu0 : 0 ≤ u a := by unfold u; positivity
  let bad := B.filter (Marked a b (u a))
  let G := B \ bad
  have count : B.card - dim a*ell a ≤ G.card := by
    have h := markingBound ex a b hb _ hu0 hu bad (fun _ hh => (mem_filter.mp hh).2)
    rw [show G = B \ bad from rfl, card_sdiff_of_subset (filter_subset ..)]
    exact Nat.sub_le_sub_left h B.card
  calc
    _ ≤ H a / 9 * G.card := Nat.mul_le_mul_left _ count
    _ = ∑ _j ∈ G, H a / 9 := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ j ∈ G, bandErrors b j (d j) := by
      apply sum_le_sum
      intro j hj
      apply unmarked_band a b j (d j) hb
      exact fun h => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,h⟩)
    _ ≤ _ := sum_le_sum_of_subset sdiff_subset

private theorem compare_band_rate (J : ℕ) (hJ : 4 ≤ J) :
    (J:ℝ)^(3/2:ℝ) / log J ≤ 4 * F (2^J) := by
  have hj : (4:ℝ) ≤ J := by exact_mod_cast hJ
  have lo : 1 < (J:ℝ)*log 2 := by nlinarith [Real.log_two_gt_d9]
  have pos : 0 < (J:ℝ)*log 2 := by linarith
  have up : (J:ℝ)*log 2 ≤ J := by nlinarith [Real.log_two_lt_d9]
  have hi : (J:ℝ) ≤ 2*((J:ℝ)*log 2) := by nlinarith [Real.log_two_gt_d9]
  have pow : (2:ℝ)^(3/2:ℝ) ≤ 4 := by
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (3:ℝ)/2 ≤ 2)).trans (by rw [Real.rpow_two]; norm_num)
  have num : (J:ℝ)^(3/2:ℝ) ≤ 4 * ((J:ℝ)*log 2)^(3/2:ℝ) := by
    refine (Real.rpow_le_rpow (by positivity) hi (by norm_num : (0:ℝ) ≤ 3/2)).trans ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) pos.le]
    exact mul_le_mul_of_nonneg_right pow (by positivity)
  have eq : log ((2^J:ℕ):ℝ) = (J:ℝ)*log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [F, eq, ← mul_div_assoc]
  exact div_le_div₀ (by positivity) num (log_pos lo) (log_le_log pos up)

/-- The digit can be chosen independently in each selected band, even after seeing π. -/
theorem selected_bands (ex : Exclusion) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ J : ℕ in atTop, ∀ b : ℕ, 2 ≤ b →
      ∀ B : Finset ℕ, J ≤ B.card → ∀ d : ℕ → ℕ,
        c * ((J:ℝ)^(3/2:ℝ) / log J) ≤ ((∑ j ∈ B, bandErrors b j (d j)) : ℕ) := by
  obtain ⟨C, cp, ev⟩ := optimize 1 5 (by decide)
  obtain ⟨N₀, hN⟩ := eventually_atTop.mp ev
  refine ⟨1/(144*C), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop 4] with J hl hJ
  intro b hb B hB d
  obtain ⟨a, ha, cap, est⟩ := hN (2^J) (hl.trans (Nat.lt_two_pow_self (n := J)).le)
  rw [Nat.log_pow Nat.one_lt_two] at cap est
  have big : 32 ≤ H a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have ht : H a ≤ 18*(H a/9) := by omega
  have jt : J ≤ 2*(B.card - dim a*ell a) := by omega
  have le : H a * J ≤ 36 * ∑ j ∈ B, bandErrors b j (d j) := by
    refine (Nat.mul_le_mul ht jt).trans ?_
    rw [show 18*(H a/9)*(2*(B.card-dim a*ell a)) =
      36*(H a/9*(B.card-dim a*ell a)) by ring]
    exact Nat.mul_le_mul_left _ (finite_selected_bands ex a b hb B d)
  have ler : (H a:ℝ)*J ≤ 36 * (↑(∑ j ∈ B, bandErrors b j (d j)) : ℝ) := by
    exact_mod_cast le
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  linarith only [compare_band_rate J hJ, est, mul_le_mul_of_nonneg_left ler cp.le]

/-- In binary choose either digit separately on each band, including its minority digit. -/
theorem selected_binary_bands (ex : Exclusion) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ J : ℕ in atTop, ∀ B : Finset ℕ, J ≤ B.card →
      ∀ d : ℕ → ℕ, (∀ j ∈ B, d j < 2) →
        c * ((J:ℝ)^(3/2:ℝ) / log J) ≤
          ((∑ j ∈ B, ((Ico (2^j) (2^(j+1))).filter fun k => digit 2 k = d j).card) : ℕ) := by
  obtain ⟨c, cp, ev⟩ := selected_bands ex
  refine ⟨c, cp, ?_⟩
  filter_upwards [ev] with J h
  intro B hB d hd
  have eq : (∑ j ∈ B, ((Ico (2^j) (2^(j+1))).filter fun k => digit 2 k = d j).card) =
      ∑ j ∈ B, bandErrors 2 j (1 - d j) := by
    apply sum_congr rfl
    intro j hj
    unfold bandErrors
    congr 1
    apply filter_congr
    intro k _
    have : digit 2 k < 2 := Nat.mod_lt _ (by decide)
    have := hd j hj
    omega
  rw [eq]
  exact h 2 le_rfl B hB (fun j => 1 - d j)

end PiExchange
