import OAI.NumberTheory.PiExponent.Approximation.SuccessiveApproximations
import OAI.NumberTheory.PiExponent.LocalAlgebra.Dimension

/-!
# Selection restricted to a class of denominators, and one more dimension margin

OpenAI's selection lemmas choose successive good approximations `p / q` of `π` among all
denominators. The same-base argument needs every chosen denominator to satisfy a predicate
`Good` (being a power of a fixed base, and large). The three lemmas below are OpenAI's
`exists_large_log_approximation`, `exists_successive_approximations` and
`exists_normalized_successive_approximations` with the predicate carried along. Their proofs are
OpenAI's proofs with one extra component.

The last lemma is OpenAI's `exists_dimension_margin` with one more eventual condition: the
limiting label ratio `2 * (m + 1) * K * B ^ m` of Lemma C is below a given `δ`.

This file is an addition to OpenAI's library made on a local branch.
-/

namespace OAI

namespace PiExponent

open Filter Topology

theorem exists_large_log_approximation_of_pred (Good : ℕ → Prop)
    (nu X : ℝ) (hnu : 0 < nu)
    (hbad : ∀ Q : ℕ, ∃ p : ℤ, ∃ q : ℕ,
      Q ≤ q ∧ Good q ∧ |Real.pi - (p : ℝ) / q| ≤ (q : ℝ) ^ (-nu)) :
    ∃ p : ℤ, ∃ q : ℕ,
      2 ≤ q ∧ X < Real.log q ∧ p ≠ 0 ∧ Good q ∧
        |Real.pi - (p : ℝ) / q| ≤ (q : ℝ) ^ (-nu) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp X)
  obtain ⟨p, q, hq, hgood, happrox⟩ := hbad (max 2 N)
  have hq2 : 2 ≤ q := le_trans (le_max_left _ _) hq
  have hNq : N ≤ q := le_trans (le_max_right _ _) hq
  have hexp : Real.exp X < (q : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hNq)
  have hlog : X < Real.log q := by
    simpa using Real.log_lt_log (Real.exp_pos X) hexp
  have hp : p ≠ 0 := by
    intro hp0
    have hpow : (q : ℝ) ^ (-nu) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ q))
        (by linarith)
    have hpi : Real.pi ≤ (q : ℝ) ^ (-nu) := by
      simpa [hp0, abs_of_pos Real.pi_pos] using happrox
    have hpi2 := Real.pi_gt_three
    linarith
  exact ⟨p, q, hq2, hlog, hp, hgood, happrox⟩

theorem exists_successive_approximations_of_pred (Good : ℕ → Prop)
    (nu : ℝ) (hnu : 0 < nu)
    (hbad : ∀ Q : ℕ, ∃ p : ℤ, ∃ q : ℕ,
      Q ≤ q ∧ Good q ∧ |Real.pi - (p : ℝ) / q| ≤ (q : ℝ) ^ (-nu))
    (T : List ℝ → ℝ) :
    ∃ p : ℕ → ℤ, ∃ q : ℕ → ℕ, ∀ n,
      2 ≤ q n ∧ p n ≠ 0 ∧
      |Real.pi - (p n : ℝ) / q n| ≤ (q n : ℝ) ^ (-nu) ∧
      1 ≤ Nat.ceil (Real.log (q n)) ∧
      T (((List.range n).reverse).map
        (fun i => ((Nat.ceil (Real.log (q i))) : ℝ))) <
          ((Nat.ceil (Real.log (q n))) : ℝ) ∧
      Good (q n) := by
  classical
  let wt : ℤ × ℕ → ℝ := fun a => (Nat.ceil (Real.log a.2) : ℝ)
  let Ok : ℤ × ℕ → Prop := fun a =>
    2 ≤ a.2 ∧ a.1 ≠ 0 ∧
    |Real.pi - (a.1 : ℝ) / a.2| ≤ (a.2 : ℝ) ^ (-nu) ∧
    1 ≤ Nat.ceil (Real.log a.2) ∧ Good a.2
  have hex (L : List (ℤ × ℕ)) :
      ∃ a : ℤ × ℕ, Ok a ∧ T (L.map wt) < wt a := by
    obtain ⟨p, q, hq, hlog, hp, hgood, happ⟩ :=
      exists_large_log_approximation_of_pred Good nu (max 1 (T (L.map wt))) hnu hbad
    have hceil : Real.log q ≤ (Nat.ceil (Real.log q) : ℝ) := Nat.le_ceil _
    have hone : 1 < (Nat.ceil (Real.log q) : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hlog hceil)
    have hnat : 1 ≤ Nat.ceil (Real.log q) := by exact_mod_cast le_of_lt hone
    exact ⟨(p, q), ⟨hq, hp, happ, hnat, hgood⟩,
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hlog hceil)⟩
  let next : List (ℤ × ℕ) → ℤ × ℕ := fun L => (hex L).choose
  have hnext (L : List (ℤ × ℕ)) : Ok (next L) ∧ T (L.map wt) < wt (next L) :=
    (hex L).choose_spec
  let hist : ℕ → List (ℤ × ℕ) := Nat.rec [] (fun _ L => next L :: L)
  let a : ℕ → ℤ × ℕ := fun n => next (hist n)
  have hhist (n : ℕ) : hist n = (List.range n).reverse.map a := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change a n :: hist n = (List.range (n + 1)).reverse.map a
      rw [ih]
      simp [List.range_succ, List.reverse_append]
  refine ⟨fun n => (a n).1, fun n => (a n).2, fun n => ?_⟩
  have hgood : Ok (a n) := (hnext (hist n)).1
  refine ⟨hgood.1, hgood.2.1, hgood.2.2.1, hgood.2.2.2.1, ?_, hgood.2.2.2.2⟩
  have hbound := (hnext (hist n)).2
  have hmap : (hist n).map wt = (List.range n).reverse.map (wt ∘ a) := by
    rw [hhist, List.map_map]
  rw [hmap] at hbound
  exact hbound

theorem exists_normalized_successive_approximations_of_pred (Good : ℕ → Prop)
    (nu X D : ℝ) (hnu : 0 < nu)
    (hbad : ∀ Q : ℕ, ∃ p : ℤ, ∃ q : ℕ,
      Q ≤ q ∧ Good q ∧ |Real.pi - (p : ℝ) / q| ≤ (q : ℝ) ^ (-nu)) :
    ∃ p : ℕ → ℤ, ∃ q : ℕ → ℕ, ∃ x : ℕ → ℝ,
      x 0 = 1 ∧
      (∀ n, x (n + 1) = (Nat.ceil (Real.log (q n)) : ℝ)) ∧
      (∀ n, 2 ≤ q n ∧ p n ≠ 0 ∧
        |Real.pi - (p n : ℝ) / q n| ≤ (q n : ℝ) ^ (-nu) ∧
        1 ≤ Nat.ceil (Real.log (q n)) ∧ X < x (n + 1)) ∧
      (∀ i, 1 ≤ x i) ∧
      (∀ i, 0 < i → D * (∏ j ∈ Finset.range i, x j) < x i) ∧
      (∀ n, Good (q n)) := by
  obtain ⟨p, q, h⟩ := exists_successive_approximations_of_pred Good nu hnu hbad
    (fun L => max X (D * L.prod))
  refine ⟨p, q, normalizedLogWeights q, rfl, fun _ => rfl, ?_, ?_, ?_,
    fun n => (h n).2.2.2.2.2⟩
  · intro n
    refine ⟨(h n).1, (h n).2.1, (h n).2.2.1, (h n).2.2.2.1, ?_⟩
    exact lt_of_le_of_lt (le_max_left _ _) (h n).2.2.2.2.1
  · intro i
    cases i with
    | zero => simp
    | succ n =>
      change (1 : ℝ) ≤ (Nat.ceil (Real.log (q n)) : ℝ)
      exact_mod_cast (h n).2.2.2.1
  · intro i hi
    cases i with
    | zero => omega
    | succ n =>
      have hprod := lt_of_le_of_lt (le_max_right _ _) (h n).2.2.2.2.1
      rw [reverse_logWeights_prod] at hprod
      exact hprod

/-- `2 * (m + 1) * r ^ m` tends to zero for `0 ≤ r < 1`. -/
theorem tendsto_two_mul_succ_mul_pow (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun m : ℕ => 2 * ((m : ℝ) + 1) * r ^ m) atTop (𝓝 0) := by
  have h1 := tendsto_self_mul_const_pow_of_lt_one hr0 hr1
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have h3 := (h1.add h2).const_mul 2
  simp only [add_zero, mul_zero] at h3
  apply h3.congr'
  filter_upwards with m
  ring

/-- OpenAI's `exists_dimension_margin` with one more condition: the limiting label ratio
`2 * (m + 1) * K * B ^ m` is below `δ`. -/
theorem exists_dimension_margin_with_label_ratio
    (theta A B C eta a b epsilon target δ : ℝ)
    (htheta : 0 < theta) (hB : 0 < B) (hC : 1 < C)
    (hsmall : C * B < 1) (hlarge : 1 < C * theta / B)
    (hratio : 1 < B / A) (heta : 0 < eta)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hepsilon : 0 < epsilon) (hδ : 0 < δ) :
    ∃ m : ℕ, 1 ≤ m ∧
      (a * (m : ℝ) + b) / dimensionV theta B C m +
        100 * (dimensionK C m : ℝ) / dimensionW B m < epsilon ∧
      target < eta ^ 2 * (B / A) ^ m / (2 * ((m : ℝ) + 1)) ∧
      2 * ((m : ℝ) + 1) * (dimensionK C m : ℝ) * B ^ m < δ := by
  have hC0 : 0 < C := zero_lt_one.trans hC
  have herrors := (tendsto_dimension_error_majorant theta B C a b hB
    hC0 hsmall hlarge).eventually (gt_mem_nhds hepsilon)
  have hcollision := (tendsto_dimension_collision A B eta hratio heta).eventually
    (eventually_gt_atTop target)
  have hfloor := (tendsto_pow_atTop_atTop_of_one_lt hC).eventually
    (eventually_ge_atTop (2 : ℝ))
  have hlabel := (tendsto_two_mul_succ_mul_pow (C * B) (mul_pos hC0 hB).le hsmall).eventually
    (gt_mem_nhds hδ)
  have hgood : ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧
      (a * (m : ℝ) + b) / dimensionV theta B C m +
        100 * (dimensionK C m : ℝ) / dimensionW B m < epsilon ∧
      target < eta ^ 2 * (B / A) ^ m / (2 * ((m : ℝ) + 1)) ∧
      2 * ((m : ℝ) + 1) * (dimensionK C m : ℝ) * B ^ m < δ := by
    filter_upwards [herrors, hcollision, hfloor, hlabel, eventually_ge_atTop 1]
      with m herror hcollision hfloor hlabel hm
    refine ⟨hm, (dimension_error_le theta B C a b htheta hB
      hC0.le ha hb m hfloor).trans_lt herror, hcollision, lt_of_le_of_lt ?_ hlabel⟩
    have hK := dimensionK_le C hC0.le m
    have hBm : 0 ≤ B ^ m := (pow_pos hB m).le
    have hm0 : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1) := by positivity
    calc 2 * ((m : ℝ) + 1) * (dimensionK C m : ℝ) * B ^ m
        = 2 * ((m : ℝ) + 1) * ((dimensionK C m : ℝ) * B ^ m) := by ring
      _ ≤ 2 * ((m : ℝ) + 1) * (C ^ m * B ^ m) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK hBm) hm0
      _ = 2 * ((m : ℝ) + 1) * (C * B) ^ m := by rw [mul_pow]
  exact hgood.exists

end PiExponent

end OAI
