import OAI.NumberTheory.PiExponent.SameBase.ArithmeticBound

/-!
# The arithmetic lower bound when a base carries a share of each denominator

`ArithmeticBound.lean` (Lemma C) treats denominators `q i = g ^ n i`. Here every denominator is
`q i = c i * g ^ n i` with an arbitrary positive integer cofactor `c i`, and the base `g`
carries at least the share `U` of `log (q i)`:

  `U * log (q i) ≤ n i * log g`,   with `0 ≤ U`.

For a nonzero full-row minor of the interpolation matrix this gives, for every cutoff `A' ≥ 0`,

  `-(1 - U * (A' * (1 - lowLabelCount / M))) + (1 - U) * meanRowWeight`
      `- (arithmetic error) - U / wmin ≤ log ‖det‖ / (M * H)`,

where `M` is the number of rows.

* `U = 1` is the bound of Lemma C (all of `log (q i)` is carried by `g`).
* `U = 0` is OpenAI's bound `-(1 - meanRowWeight) - (arithmetic error)`.

Two steps of Lemma C used `q i = g ^ n i`, and both are replaced here:

* in the row expansion of the cleared minor, the cofactor `∏ i, c i ^ k i` is a positive
  integer and is moved into the Gaussian-integer coefficient
  (`cleared_selectedMinor_expansion_of_factor`);
* in the shift cost, `log (q i) = n i * log g` is replaced by the share inequality
  (`shift_log_cost_lower_of_share`).

Everything else follows `ArithmeticBound.lean`. The statements are for one fixed degree `H`; no
limit is taken here.

This file is an addition to OpenAI's library made on a local branch.
-/

namespace OAI

namespace PiExponent

namespace SameBase

open scoped BigOperators
open MatrixArithmetic

variable {m : ℕ}

/-- The exponent of `g` attached to a shift `k` is at least `U` times the shifted weight, up to
rounding, when `g` carries at least the share `U` of each `log (q i)`. Compare
`shift_log_cost_lower`, which is the case `q i = g ^ n i` and `U = 1`. -/
theorem shift_log_cost_lower_of_share (q : Fin m → ℕ) (g : ℕ) (n : Fin m → ℕ) (U : ℝ)
    (hU : 0 ≤ U) (hshare : ∀ i, U * Real.log (q i) ≤ (n i : ℝ) * Real.log g)
    (hq : ∀ i, 2 ≤ q i) (β k : Fin m → ℕ) {wmin H : ℝ}
    (hmin : 0 < wmin) (hwmin : ∀ i, wmin ≤ logWeights q i)
    (hbudget : ∑ i, logWeights q i * ((β i + k i : ℕ) : ℝ) ≤ H) :
    U * ((∑ i, logWeights q i * ((β i + k i : ℕ) : ℝ)) - (∑ i, (β i : ℝ) * logWeights q i) -
        H / wmin) ≤ ((∑ i, n i * k i : ℕ) : ℝ) * Real.log g := by
  have hceil : ∀ i, logWeights q i - 1 ≤ Real.log (q i) := by
    intro i
    have hq1 : (1 : ℝ) ≤ q i := by
      exact_mod_cast (by have := hq i; omega : 1 ≤ q i)
    have hlt := Nat.ceil_lt_add_one (Real.log_nonneg hq1)
    unfold logWeights
    linarith
  have hk : (∑ i, (k i : ℝ)) ≤ H / wmin := by
    have h1 := Arithmetic.sum_exponents_le_weight_div Finset.univ (fun i => β i + k i)
      (logWeights q) wmin hmin (fun i _ => hwmin i)
    have h2 : (∑ i, ((β i + k i : ℕ) : ℝ) * logWeights q i) / wmin ≤ H / wmin := by
      apply div_le_div_of_nonneg_right _ hmin.le
      simpa only [mul_comm] using hbudget
    have h3 : (∑ i, (k i : ℝ)) ≤ ∑ i, ((β i + k i : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) (β i)]
    linarith
  have hmain : (∑ i, (k i : ℝ) * (U * (logWeights q i - 1))) ≤
      ((∑ i, n i * k i : ℕ) : ℝ) * Real.log g := by
    rw [Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [Nat.cast_mul, mul_comm (n i : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (hceil i) hU).trans (hshare i)) (Nat.cast_nonneg _)
  have hsplit : (∑ i, (k i : ℝ) * (U * (logWeights q i - 1))) =
      U * ((∑ i, logWeights q i * ((β i + k i : ℕ) : ℝ)) - (∑ i, (β i : ℝ) * logWeights q i) -
        ∑ i, (k i : ℝ)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  rw [hsplit] at hmain
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hU) hmain
  linarith

variable {K : ℕ} {w0 v0 θ F H : ℝ}

/-- Row expansion of the cleared selected minor, with the denominators written as
`q i = c i * g ^ n i`. The power of `g` is separated; the cofactor `∏ i, c i ^ k i` is part of
the Gaussian-integer coefficient. Compare `cleared_selectedMinor_expansion`, the case
`c i = 1`. -/
theorem cleared_selectedMinor_expansion_of_factor (p : Fin m → ℤ) (q : Fin m → ℕ) (g : ℕ)
    (c n : Fin m → ℕ) (hqg : ∀ i, q i = c i * g ^ n i) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (selection : InterpolationMatrix.Row K v0 θ (logWeights q) H →
      InterpolationMatrix.Column w0 (logWeights q) H)
    (ρ σ : InterpolationMatrix.Row K v0 θ (logWeights q) H) :
    (denominator q (truncationOrders q F v0) H : ℂ) *
      (rowScale q (fun i => ρ.2.1 i.succ) : ℂ) *
        ((columnScale q (fun i => (selection σ).1 i.succ) : ℂ) *
          selectedMinor K w0 v0 θ F H p q selection ρ σ) =
    ∑ t : Fin (ρ.2.1 0 + 1) × (∀ i : Fin m, Fin (⌊H / logWeights q i⌋₊ + 1)),
      ((g : ℂ) ^ (∑ i, n i * (t.2 i : ℕ)) *
        ((((∏ i, c i ^ (t.2 i : ℕ) : ℕ) : GaussianInt) *
          expansionScalarInt (truncationOrders q F v0) (fun i => ⌊H / logWeights q i⌋₊)
            (ρ.2.1 0) (fun i => ρ.2.1 i.succ) t.1 t.2 : GaussianInt) : ℂ)) *
        ((pureEntry p ρ.1.val t.1 (fun i => ρ.2.1 i.succ + (t.2 i : ℕ))
          ((selection σ).1 0) (fun i => (selection σ).1 i.succ) : GaussianInt) : ℂ) := by
  have hw : ∀ i, 0 < logWeights q i := fun i => ceil_log_weight_pos (hq i)
  have he := cleared_entry_expansion (truncationOrders q F v0) q
    (fun i => ⌊H / logWeights q i⌋₊) p (fun i => by have := hq i; omega) ρ.1.val (ρ.2.1 0)
    ((selection σ).1 0) (fun i => ρ.2.1 i.succ) (fun i => (selection σ).1 i.succ)
    (column_coordinate_le_floor hw0 hw (selection σ))
  have hL : (denominator q (truncationOrders q F v0) H : ℂ) *
      (rowScale q (fun i => ρ.2.1 i.succ) : ℂ) *
        ((columnScale q (fun i => (selection σ).1 i.succ) : ℂ) *
          selectedMinor K w0 v0 θ F H p q selection ρ σ) =
      (∏ i, (Nat.lcmUpto (truncationOrders q F v0 i) : ℂ) ^ ⌊H / logWeights q i⌋₊) *
        (∏ i, (q i : ℂ) ^ (selection σ).1 i.succ) / (∏ i, (q i : ℂ) ^ ρ.2.1 i.succ) *
        InterpolationMatrix.entry (fun i => 2 * Complex.I * (p i : ℂ) / (q i : ℂ))
          (fun i => InterpolationMatrix.truncatedLog (truncationOrders q F v0 i))
          ρ.1.val (ρ.2.1 0) (fun i => ρ.2.1 i.succ) ((selection σ).1 0)
          (fun i => (selection σ).1 i.succ) := by
    simp only [denominator, rowScale, columnScale, selectedMinor,
      InterpolationMatrix.truncatedLogMatrix, InterpolationMatrix.matrix,
      Matrix.submatrix_apply, id_eq,
      Complex.ofReal_prod, Complex.ofReal_pow, Complex.ofReal_natCast,
      Complex.ofReal_inv]
    have hcenters : rationalCenters p q =
        (fun i => 2 * Complex.I * (p i : ℂ) / (q i : ℂ)) := rfl
    rw [hcenters]
    ring
  rw [hL, he, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro σ' _
  apply Finset.sum_congr rfl
  intro k _
  have hpow : (∏ i, (q i : ℂ) ^ (k i : ℕ)) =
      (g : ℂ) ^ (∑ i, n i * (k i : ℕ)) * ((∏ i, c i ^ (k i : ℕ) : ℕ) : ℂ) := by
    rw [← Finset.prod_pow_eq_pow_sum, Nat.cast_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [hqg i, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, mul_pow, ← pow_mul, mul_comm]
  have hcast : ((((∏ i, c i ^ (k i : ℕ) : ℕ) : GaussianInt) *
      expansionScalarInt (truncationOrders q F v0) (fun i => ⌊H / logWeights q i⌋₊)
        (ρ.2.1 0) (fun i => ρ.2.1 i.succ) σ' k : GaussianInt) : ℂ) =
      ((∏ i, c i ^ (k i : ℕ) : ℕ) : ℂ) *
        expansionScalar (truncationOrders q F v0) (fun i => ⌊H / logWeights q i⌋₊)
          (ρ.2.1 0) (fun i => ρ.2.1 i.succ) σ' (fun i => (k i : ℕ)) := by
    rw [GaussianInt.toComplex_mul, expansionScalarInt_cast]
    congr 1
    exact map_natCast GaussianInt.toComplex _
  rw [hpow, hcast]
  ring

/-- **Clearing form.** When `g` carries at least the share `U` of each `log (q i)`, the clearing
bound of `MatrixArithmetic.selectedMinor_clearing_bound` improves by `U` times the counting
term of Lemma C. Compare `selectedMinor_sameBase_clearing_bound`, the case `U = 1`. -/
theorem selectedMinor_partlySmooth_clearing_bound (p : Fin m → ℤ) (q : Fin m → ℕ) (g : ℕ)
    (hg : 1 ≤ g) (c n : Fin m → ℕ) (hqg : ∀ i, q i = c i * g ^ n i) (U : ℝ) (hU : 0 ≤ U)
    (hshare : ∀ i, U * Real.log (q i) ≤ (n i : ℝ) * Real.log g) (hq : ∀ i, 2 ≤ q i)
    (hw0 : 0 < w0) (hH : 0 < H) {wmin A' : ℝ} (hmin : 0 < wmin)
    (hwmin : ∀ i, wmin ≤ logWeights q i) (hA' : 0 ≤ A')
    (selection : InterpolationMatrix.Row K v0 θ (logWeights q) H →
      InterpolationMatrix.Column w0 (logWeights q) H)
    (hdet : (selectedMinor K w0 v0 θ F H p q selection).det ≠ 0) :
    U * (A' * H * ((Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ) -
        lowLabelCount K w0 q A' H) - rowWeightedSum K v0 θ q H -
        (Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ) * (H / wmin)) -
      (Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ) *
        Real.log (denominator q (truncationOrders q F v0) H) -
      columnCost q selection + rowCost K v0 θ q H ≤
      Real.log ‖(selectedMinor K w0 v0 θ F H p q selection).det‖ := by
  classical
  have hqpos : ∀ i, 0 < q i := fun i => lt_of_lt_of_le (by decide) (hq i)
  have hw : ∀ i, 0 < logWeights q i := fun i => ceil_log_weight_pos (hq i)
  have hD : 0 < denominator q (truncationOrders q F v0) H := denominator_pos _ _ _
  have hc := cleared_det_log_bound_with_power
    (selectedMinor K w0 v0 θ F H p q selection)
    (fun ρ => denominator q (truncationOrders q F v0) H * rowScale q (fun i => ρ.2.1 i.succ))
    (fun σ => columnScale q (fun i => (selection σ).1 i.succ))
    (fun ρ => mul_pos hD (rowScale_pos hqpos _)) (fun σ => columnScale_pos hqpos _) hdet
    g hg
    (U * (A' * H * ((Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ) -
        lowLabelCount K w0 q A' H) - rowWeightedSum K v0 θ q H -
        (Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ) * (H / wmin)))
    (fun ρ (t : Fin (ρ.2.1 0 + 1) × (∀ i : Fin m, Fin (⌊H / logWeights q i⌋₊ + 1))) =>
      ∑ i, n i * (t.2 i : ℕ))
    (fun ρ t => ((∏ i, c i ^ (t.2 i : ℕ) : ℕ) : GaussianInt) *
      expansionScalarInt (truncationOrders q F v0) (fun i => ⌊H / logWeights q i⌋₊)
        (ρ.2.1 0) (fun i => ρ.2.1 i.succ) t.1 t.2)
    (fun ρ t σ => pureEntry p ρ.1.val t.1 (fun i => ρ.2.1 i.succ + (t.2 i : ℕ))
      ((selection σ).1 0) (fun i => (selection σ).1 i.succ))
    (fun ρ σ => by
      rw [Complex.ofReal_mul]
      exact cleared_selectedMinor_expansion_of_factor p q g c n hqg hq hw0 selection ρ σ)
    ?_
  · simp_rw [Real.log_mul hD.ne' (rowScale_pos hqpos _).ne'] at hc
    rw [Finset.sum_add_distrib, Finset.sum_const] at hc
    simp only [Finset.card_univ, nsmul_eq_mul, log_rowScale hqpos, log_columnScale hqpos,
      Finset.sum_neg_distrib] at hc
    dsimp [columnCost, rowCost]
    linarith
  · intro f hf
    let b : InterpolationMatrix.Row K v0 θ (logWeights q) H → Fin m → ℕ :=
      fun ρ i => ρ.2.1 i.succ + ((f ρ).2 i : ℕ)
    let label : InterpolationMatrix.Row K v0 θ (logWeights q) H → ℕ × ℕ × (Fin m → ℕ) :=
      fun ρ => (ρ.1.val, ((f ρ).1 : ℕ), b ρ)
    have hinj : Function.Injective label := by
      intro ρ ρ' hρ
      by_contra hne
      apply hf
      apply Matrix.det_zero_of_row_eq hne
      funext σ
      have h1 : ρ.1.val = ρ'.1.val := congrArg Prod.fst hρ
      have h2 : ((f ρ).1 : ℕ) = ((f ρ').1 : ℕ) := congrArg (fun x => x.2.1) hρ
      have h3 : b ρ = b ρ' := congrArg (fun x => x.2.2) hρ
      show pureEntry p ρ.1.val ((f ρ).1 : ℕ) (b ρ) _ _ =
        pureEntry p ρ'.1.val ((f ρ').1 : ℕ) (b ρ') _ _
      rw [h1, h2, h3]
    have hrow : ∀ ρ, ((f ρ).1 : ℕ) ≤ ⌊H / w0⌋₊ ∧
        ∑ i, logWeights q i * (b ρ i : ℝ) ≤ H := by
      intro ρ
      have hex : ∃ σ, pureEntry p ρ.1.val ((f ρ).1 : ℕ) (b ρ) ((selection σ).1 0)
          (fun i => (selection σ).1 i.succ) ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hf (Matrix.det_eq_zero_of_row_eq_zero ρ (fun σ => hall σ))
      obtain ⟨σ, hσ⟩ := hex
      obtain ⟨hσh, hbα⟩ := pureEntry_ne_zero_imp p _ _ _ _ _ hσ
      have hcol := InterpolationMatrix.column_weight_le hw0 hw (selection σ)
      have hsum : ∑ i, logWeights q i * (b ρ i : ℝ) ≤
          ∑ i, logWeights q i * ((selection σ).1 i.succ : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hbα i) (hw i).le
      have hsum0 : 0 ≤ ∑ i, logWeights q i * ((selection σ).1 i.succ : ℝ) :=
        Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le (Nat.cast_nonneg _))
      have hh0 : 0 ≤ w0 * ((selection σ).1 0 : ℝ) := mul_nonneg hw0.le (Nat.cast_nonneg _)
      constructor
      · apply Nat.le_floor
        rw [le_div_iff₀ hw0]
        have hcast : (((f ρ).1 : ℕ) : ℝ) ≤ ((selection σ).1 0 : ℝ) := by exact_mod_cast hσh
        nlinarith
      · linarith
    let W : ℕ × ℕ × (Fin m → ℕ) → ℝ := fun x => ∑ i, logWeights q i * (x.2.2 i : ℝ)
    let S : Finset (ℕ × ℕ × (Fin m → ℕ)) :=
      Finset.range K ×ˢ (Finset.range (⌊H / w0⌋₊ + 1) ×ˢ
        realWeightedSimplex (logWeights q) (A' * H))
    have hScard : S.card = lowLabelCount K w0 q A' H := by
      simp only [S, Finset.card_product, Finset.card_range, lowLabelCount, Nat.mul_assoc]
    have hcount := sum_weight_ge_of_injective_labels label hinj W
      (fun ρ => Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le (Nat.cast_nonneg _)))
      (A' * H) (mul_nonneg hA' hH.le) S
      (fun ρ hle => Finset.mem_product.mpr ⟨Finset.mem_range.mpr ρ.1.isLt,
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hrow ρ).1),
          (mem_realWeightedSimplex hw).mpr hle⟩⟩)
    rw [hScard] at hcount
    have hper : ∀ ρ : InterpolationMatrix.Row K v0 θ (logWeights q) H,
        U * (W (label ρ) - (∑ i, (ρ.2.1 i.succ : ℝ) * logWeights q i) - H / wmin) ≤
          ((∑ i, n i * ((f ρ).2 i : ℕ) : ℕ) : ℝ) * Real.log g := fun ρ =>
      shift_log_cost_lower_of_share q g n U hU hshare hq (fun i => ρ.2.1 i.succ)
        (fun i => ((f ρ).2 i : ℕ)) hmin hwmin (hrow ρ).2
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun ρ _ => hper ρ)
    rw [← Finset.mul_sum] at hsum
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      at hsum
    rw [Nat.cast_sum, Finset.sum_mul]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hU) hsum
    unfold rowWeightedSum
    linarith

/-- **Finite form.** The arithmetic lower bound for one degree `H` when `g` carries at least the
share `U` of each `log (q i)`. The term `(1 - U) * meanRowWeight` is what remains of OpenAI's
main term `-(1 - meanRowWeight)`; at `U = 1` it vanishes and the bound is
`selectedMinor_sameBase_arithmetic_lower_bound`. -/
theorem selectedMinor_partlySmooth_arithmetic_lower_bound {wmin A' : ℝ}
    (p : Fin m → ℤ) (q : Fin m → ℕ) (g : ℕ) (hg : 1 ≤ g) (c n : Fin m → ℕ)
    (hqg : ∀ i, q i = c i * g ^ n i) (U : ℝ) (hU : 0 ≤ U)
    (hshare : ∀ i, U * Real.log (q i) ≤ (n i : ℝ) * Real.log g) (hq : ∀ i, 2 ≤ q i)
    (hK : 0 < K) (hw0 : 0 < w0) (hv0 : 0 < v0) (hθ : 0 < θ)
    (hF : 0 ≤ F) (hH : 0 < H) (hmin : 0 < wmin)
    (hwmin : ∀ i, wmin ≤ logWeights q i) (hA' : 0 ≤ A')
    (selection : InterpolationMatrix.Row K v0 θ (logWeights q) H →
      InterpolationMatrix.Column w0 (logWeights q) H)
    (hdet : (selectedMinor K w0 v0 θ F H p q selection).det ≠ 0) :
    -(1 - U * (A' * (1 - (lowLabelCount K w0 q A' H : ℝ) /
        (Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ)))) +
      (1 - U) * meanRowWeight K v0 θ q H -
      (Arithmetic.lcmConstant * F * m / v0 +
        Arithmetic.lcmConstant * ∑ i, 1 / logWeights q i + (θ / wmin + U / wmin)) ≤
      Real.log ‖(selectedMinor K w0 v0 θ F H p q selection).det‖ /
        ((Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ) * H) := by
  have hw : ∀ i, 0 < logWeights q i := fun i => ceil_log_weight_pos (hq i)
  have hM : 0 < (Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ) := by
    exact_mod_cast actual_row_card_pos hK hv0 hθ hH hw
  have hMH : 0 < (Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ) * H :=
    mul_pos hM hH
  have hclear := selectedMinor_partlySmooth_clearing_bound (F := F) p q g hg c n hqg U hU
    hshare hq hw0 hH hmin hwmin hA' selection hdet
  have hrow (ρ : InterpolationMatrix.Row K v0 θ (logWeights q) H) :=
    Arithmetic.row_log_cost_lower Finset.univ (fun i => ρ.2.1 i.succ) q
      wmin (H * θ) hmin (fun i _ => hwmin i) (row_weighted_cost_le hv0 hθ hw ρ)
  have hr := Finset.sum_le_sum (s := Finset.univ) (fun ρ _ => hrow ρ)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hr
  have hrow' : rowWeightedSum K v0 θ q H -
      (Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ) * (H * θ / wmin) ≤
      rowCost K v0 θ q H := by
    simpa only [rowWeightedSum, rowCost, logWeights] using hr
  have hden := mul_le_mul_of_nonneg_left (log_denominator_le (q := q) F v0 H hF hv0 hH hw) hM.le
  have hcol : columnCost q selection ≤
      (Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ) * H :=
    selected_column_log_cost_le q hq hw0 selection
  have hmean : meanRowWeight K v0 θ q H *
      ((Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ) * H) =
      rowWeightedSum K v0 θ q H := by
    unfold meanRowWeight
    exact div_mul_cancel₀ _ hMH.ne'
  have hid : (Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ) * H *
      (A' * (1 - (lowLabelCount K w0 q A' H : ℝ) /
        (Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ))) =
      A' * H * ((Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ) -
        lowLabelCount K w0 q A' H) := by
    field_simp
  apply (le_div_iff₀ hMH).mpr
  have hexpand : (-(1 - U * (A' * (1 - (lowLabelCount K w0 q A' H : ℝ) /
        (Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ)))) +
      (1 - U) * meanRowWeight K v0 θ q H -
      (Arithmetic.lcmConstant * F * m / v0 +
        Arithmetic.lcmConstant * ∑ i, 1 / logWeights q i + (θ / wmin + U / wmin))) *
      ((Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ) * H) =
      U * (A' * H * ((Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ) -
        lowLabelCount K w0 q A' H) - rowWeightedSum K v0 θ q H -
        (Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ) * (H / wmin)) -
      (Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ) *
        (H * (Arithmetic.lcmConstant * F * m / v0 +
          Arithmetic.lcmConstant * ∑ i, 1 / logWeights q i)) -
      (Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ) * H +
      (rowWeightedSum K v0 θ q H -
        (Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ) *
          (H * θ / wmin)) := by
    rw [← hid, ← hmean]
    ring
  rw [hexpand]
  linarith

end SameBase

end PiExponent

end OAI
