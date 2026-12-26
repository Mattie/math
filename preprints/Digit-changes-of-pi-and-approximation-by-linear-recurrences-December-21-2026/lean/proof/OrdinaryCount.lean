import OrdinaryPacking

namespace PiClose
open Real Finset Filter
open scoped Topology

noncomputable def ordinaryScale (ε : ℝ) : ℝ := (1 / ε)^2 * log (1 / ε)

noncomputable def ordinaryBudget (D ε : ℝ) : ℕ := ⌈D * ordinaryScale ε⌉₊

def OrdinaryTail (D ε : ℝ) : Set ℚ :=
  {x ∈ OrdinarySet ε | (ordinaryBudget D ε : ℝ)^2 ≤ log x.den}

private theorem card_low_of_partition {ε B : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hB : 1 ≤ B) (hT : 1 ≤ 2 * log 2 / ε)
    (s : Finset ℚ) (hs : ∀ x ∈ s, OrdinaryApprox ε x)
    (ht : ∀ x ∈ s, log x.den ≤ B) :
    (s.card : ℝ) ≤ 9 * (2 / ε + 1) + 4 * log B / ε + 1 := by
  classical
  let T := 2 * log 2 / ε
  let a := s.filter fun x => log x.den ≤ T
  let b := s.filter fun x => ¬ log x.den ≤ T
  have ha := ordinary_small_packing hε.le a
    (fun x hx => hs x (mem_filter.mp hx).1) (fun x hx => (mem_filter.mp hx).2)
  have hb := ordinary_medium_packing hε b
    (fun x hx => hs x (mem_filter.mp hx).1)
    (fun x hx => ⟨(lt_of_not_ge (mem_filter.mp hx).2).le, ht x (mem_filter.mp hx).1⟩)
  have hsum : (a.card : ℝ) + b.card = s.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := s) (p := fun x => log x.den ≤ T)
  have hdiv : T / log 2 = 2 / ε := by
    dsimp [T]
    field_simp [hε.ne', (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  have hac : (a.card : ℝ) ≤ 9 * (2 / ε + 1) := by
    rw [hdiv] at ha
    have hc : (a.card : ℝ) ≤ ((⌊2 / ε⌋₊ : ℝ) + 1) * 9 := by exact_mod_cast ha
    nlinarith [Nat.floor_le (by positivity : 0 ≤ 2 / ε)]
  have hlogB := Real.log_nonneg hB
  have hg : ε / 4 ≤ log (1 + ε / 2) := by
    refine le_trans ?_ (Real.le_log_one_add_of_nonneg (by positivity))
    apply (le_div_iff₀ (by positivity : 0 < ε / 2 + 2)).mpr
    nlinarith
  have hbdiv : (log B - log T) / log (1 + ε / 2) ≤ 4 * log B / ε := by
    apply (div_le_iff₀ (lt_of_lt_of_le (by positivity : 0 < ε / 4) hg)).mpr
    have hp := mul_le_mul_of_nonneg_left hg
      (by positivity : 0 ≤ 4 * log B / ε)
    have hz : (4 * log B / ε) * (ε / 4) = log B := by field_simp
    rw [hz] at hp
    linarith [Real.log_nonneg hT]
  have hbc : (b.card : ℝ) ≤ 4 * log B / ε + 1 := by
    have hc : (b.card : ℝ) ≤
        ⌊(log B - log T) / log (1 + ε / 2)⌋₊ + 1 := by exact_mod_cast hb
    by_cases h : 0 ≤ (log B - log T) / log (1 + ε / 2)
    · linarith [Nat.floor_le h]
    · rw [Nat.floor_eq_zero.mpr (by linarith : (log B - log T) / log (1 + ε / 2) < 1)] at hc
      have := Real.log_nonneg hB
      push_cast at hc
      linarith [show 0 ≤ 4 * log B / ε by positivity]
  linarith

/-- Inverse-precision formulation of the explicit small-height loss. -/
theorem ordinary_small_for_budget {D x : ℝ} (hD : 4 < D)
    (hx : max (D + 1) (exp 1) ≤ x) (s : Finset ℚ)
    (hs : ∀ q ∈ s, OrdinaryApprox (1 / x) q)
    (ht : ∀ q ∈ s, log q.den < (ordinaryBudget D (1 / x) : ℝ)^2) :
    (s.card : ℝ) ≤ 60 * x * log x := by
  have hx₁ : 1 ≤ x := (Real.one_le_exp (by norm_num)).trans ((le_max_right _ _).trans hx)
  have hxp : 0 < x := zero_lt_one.trans_le hx₁
  have hl : 1 ≤ log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (by positivity) ((le_max_right _ _).trans hx)
  have hD₀ : 0 < D := by linarith
  have hmdef : (ordinaryBudget D (1 / x) : ℝ) = (⌈D * (x^2 * log x)⌉₊ : ℝ) := by
    simp [ordinaryBudget, ordinaryScale]
  have hm₁ : 1 ≤ (ordinaryBudget D (1 / x) : ℝ) := by
    rw [hmdef]
    have hprod : 1 ≤ x^2 * log x :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx₁) hl
    exact (by nlinarith : 1 ≤ D * (x^2 * log x)).trans (Nat.le_ceil _)
  have hml : (ordinaryBudget D (1 / x) : ℝ) ≤ x^4 := by
    rw [hmdef]
    have h := (Nat.ceil_lt_add_one (by positivity : 0 ≤ D * (x^2 * log x))).le
    have hlog : log x ≤ x := (Real.log_le_sub_one_of_pos hxp).trans (by linarith)
    have hDx : D + 1 ≤ x := (le_max_left _ _).trans hx
    have hcube : 1 ≤ x^3 := one_le_pow₀ hx₁
    calc
      _ ≤ D * (x^2 * log x) + 1 := h
      _ ≤ (D + 1) * x^3 := by
        have := mul_le_mul_of_nonneg_left hlog (show 0 ≤ D * x^2 by positivity)
        nlinarith
      _ ≤ x^4 := by nlinarith [mul_le_mul_of_nonneg_right hDx (show 0 ≤ x^3 by positivity)]
  have hlg := Real.log_le_log (zero_lt_one.trans_le hm₁) hml
  rw [Real.log_pow] at hlg
  have hb : 1 ≤ (ordinaryBudget D (1 / x) : ℝ)^2 := one_le_pow₀ hm₁
  have hT : 1 ≤ 2 * log 2 / (1 / x) := by
    rw [div_div_eq_mul_div, div_one]
    nlinarith [Real.log_two_gt_d9]
  have hc := card_low_of_partition (one_div_pos.mpr hxp) (by simpa using one_div_le_one_div_of_le zero_lt_one hx₁)
    hb hT s hs (fun q hq => (ht q hq).le)
  rw [Real.log_pow] at hc
  simp only [Nat.cast_ofNat, div_div_eq_mul_div, div_one] at hc
  have h1 : 1 ≤ x * log x := one_le_mul_of_one_le_of_one_le hx₁ hl
  nlinarith [mul_le_mul_of_nonneg_right hlg hxp.le,
    mul_le_mul_of_nonneg_left hl hxp.le]


/-- Convert the tail exclusion at every budget above four to the claimed count. -/
theorem ordinary_rational_count_of_tail
    (tail : ∀ D : ℝ, 4 < D → ∀ᶠ ε in 𝓝[Set.Ioi (0 : ℝ)] 0,
      (OrdinaryTail D ε).ncard < ordinaryBudget D ε)
    {C : ℝ} (hC : 4 < C) :
    ∀ᶠ ε in 𝓝[Set.Ioi (0 : ℝ)] 0, (OrdinarySet ε).Finite ∧
      ((OrdinarySet ε).ncard : ℝ) ≤ C * ordinaryScale ε := by
  classical
  let D := (4 + C) / 2
  have hD : 4 < D := by dsimp [D]; linarith
  have hδ : 0 < C - D := by dsimp [D]; linarith
  have hxlim : Tendsto (fun ε : ℝ => 1 / ε) (𝓝[Set.Ioi (0 : ℝ)] 0) atTop := by
    simpa [one_div] using (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hlarge := (tendsto_atTop.1 hxlim) (max (max (D + 1) (exp 1)) (61 / (C - D)))
  have hpos : ∀ᶠ ε : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0, 0 < ε := self_mem_nhdsWithin
  filter_upwards [hlarge, hpos, tail D hD] with ε he hp htail
  let x : ℝ := 1 / ε
  have hx : max (D + 1) (exp 1) ≤ x := (le_max_left _ _).trans he
  have hxd : 61 / (C - D) ≤ x := (le_max_right _ _).trans he
  have hx₁ : 1 ≤ x := (Real.one_le_exp (by norm_num)).trans ((le_max_right _ _).trans hx)
  have hxl : 1 ≤ log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (by positivity) ((le_max_right _ _).trans hx)
  have hε₁ : ε ≤ 1 := by
    exact by simpa using (le_div_iff₀ hp).mp hx₁
  have hf := ordinarySet_finite hp hε₁
  refine ⟨hf, ?_⟩
  let s := hf.toFinset
  let a := s.filter fun q => log q.den < (ordinaryBudget D ε : ℝ)^2
  let b := s.filter fun q => ¬ log q.den < (ordinaryBudget D ε : ℝ)^2
  have hsum : (a.card : ℝ) + b.card = (OrdinarySet ε).ncard := by
    rw [Set.ncard_eq_toFinset_card _ hf]
    have hn : a.card + b.card = s.card := Finset.card_filter_add_card_filter_not _
    exact_mod_cast hn
  have hre : 1 / x = ε := by simp [x]
  have ha : (a.card : ℝ) ≤ 60 * x * log x := by
    apply ordinary_small_for_budget hD hx a
    · intro q hq
      rw [hre]
      exact hf.mem_toFinset.mp (mem_filter.mp hq).1
    · intro q hq
      rw [hre]
      exact (mem_filter.mp hq).2
  have hb : (b.card : ℝ) ≤ D * ordinaryScale ε + 1 := by
    have hf' : (OrdinaryTail D ε).Finite := hf.subset (fun _ h => h.1)
    have hbc : b.card ≤ (OrdinaryTail D ε).ncard := by
      apply Finset.card_le_ncard hf'
      intro q hq
      exact ⟨hf.mem_toFinset.mp (mem_filter.mp hq).1, le_of_not_gt (mem_filter.mp hq).2⟩
    have hcast : (b.card : ℝ) ≤ (ordinaryBudget D ε : ℝ) := by
      exact_mod_cast (hbc.trans htail.le)
    have hnon : 0 ≤ D * ordinaryScale ε := by
      have hD₀ : 0 ≤ D := by linarith
      change 0 ≤ D * (x^2 * log x)
      positivity
    exact hcast.trans (Nat.ceil_lt_add_one hnon).le
  have hroom : 60 * x * log x + 1 ≤ (C - D) * ordinaryScale ε := by
    have hmul := (div_le_iff₀ hδ).mp hxd
    have hxlog : 1 ≤ x * log x := one_le_mul_of_one_le_of_one_le hx₁ hxl
    have h := mul_le_mul_of_nonneg_right hmul (show 0 ≤ x * log x by positivity)
    change 60 * x * log x + 1 ≤ (C - D) * (x^2 * log x)
    nlinarith
  nlinarith

end PiClose