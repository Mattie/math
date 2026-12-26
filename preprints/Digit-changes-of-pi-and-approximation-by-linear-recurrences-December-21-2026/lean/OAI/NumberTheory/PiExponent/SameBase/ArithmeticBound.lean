import OAI.NumberTheory.PiExponent.SameBase.DetDivisibility
import OAI.NumberTheory.PiExponent.SameBase.EntryExpansion
import OAI.NumberTheory.PiExponent.SameBase.LabelCounting

/-!
# Lemma C: the same-base arithmetic lower bound (finite form)

OpenAI's arithmetic lemma (`MatrixArithmetic.selectedMinor_arithmetic_lower_bound`) bounds a
nonzero full-row minor of the interpolation matrix from below using only "a nonzero Gaussian
integer has norm at least one". This file proves the stronger bound that holds when every
denominator `q i` is a power of one integer `g`:

  `-(1 - A' * (1 - lowLabelCount / M)) - (arithmetic error) - 1 / wmin ≤ log ‖det‖ / (M * H)`

for every cutoff `A' ≥ 0`, where `M` is the number of rows. In OpenAI's bound the main term is
`-(1 - meanRowWeight)`, and `meanRowWeight ≤ θ`.

The statement is for one fixed degree `H`; no limit is taken here.

This file is an addition to OpenAI's library made on a local branch.
-/

namespace OAI

namespace PiExponent

namespace SameBase

open scoped BigOperators
open MatrixArithmetic

section Abstract

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {δ : ι → Type*} [∀ i, Fintype (δ i)]

/-- Clearing bound with the extra common power: the analogue of
`Arithmetic.cleared_det_log_bound_of_entries` when the cleared matrix has a row expansion whose
admissible terms all carry at least `B / log g` powers of `g`. -/
theorem cleared_det_log_bound_with_power (A : Matrix ι ι ℂ) (r c : ι → ℝ)
    (hr : ∀ i, 0 < r i) (hc : ∀ i, 0 < c i) (hA : A.det ≠ 0)
    (g : ℕ) (hg : 1 ≤ g) (B : ℝ)
    (e : ∀ i, δ i → ℕ) (z : ∀ i, δ i → GaussianInt) (C : ∀ i, δ i → ι → GaussianInt)
    (hN : ∀ i j, (r i : ℂ) * ((c j : ℂ) * A i j) =
      ∑ t, ((g : ℂ) ^ e i t * (z i t : ℂ)) * (C i t j : ℂ))
    (hB : ∀ f : (∀ i, δ i), Matrix.det (fun i j => C i (f i) j) ≠ 0 →
      B ≤ ((∑ i, e i (f i) : ℕ) : ℝ) * Real.log g) :
    B - (∑ i, Real.log (r i)) - ∑ j, Real.log (c j) ≤ Real.log ‖A.det‖ := by
  let N : Matrix ι ι ℂ := fun i j => (r i : ℂ) * ((c j : ℂ) * A i j)
  have hd : N.det = (∏ i, (r i : ℂ)) * (∏ j, (c j : ℂ)) * A.det :=
    Arithmetic.det_row_column_scale A _ _
  have hr' : (∏ i, (r i : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => by exact_mod_cast (hr i).ne')
  have hc' : (∏ j, (c j : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => by exact_mod_cast (hc j).ne')
  have hNdet : N.det ≠ 0 := by
    rw [hd]
    exact mul_ne_zero (mul_ne_zero hr' hc') hA
  have h := le_log_norm_det_of_row_expansion N g hg B e z C hN hB hNdet
  have hrp : 0 < ∏ i, r i := Finset.prod_pos (fun i _ => hr i)
  have hcp : 0 < ∏ i, c i := Finset.prod_pos (fun i _ => hc i)
  have hn : 0 < ‖A.det‖ := norm_pos_iff.mpr hA
  have hnorm : ‖N.det‖ = (∏ i, r i) * (∏ j, c j) * ‖A.det‖ := by
    rw [hd, norm_mul, norm_mul, norm_prod, norm_prod]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr _), abs_of_pos (hc _)]
  rw [hnorm, Real.log_mul (mul_pos hrp hcp).ne' hn.ne', Real.log_mul hrp.ne' hcp.ne',
    Real.log_prod (fun i _ => (hr i).ne'), Real.log_prod (fun i _ => (hc i).ne')] at h
  linarith

end Abstract

variable {m : ℕ}

/-- A nonzero pure functional forces `σ ≤ h` and `b ≤ α`. -/
theorem pureEntry_ne_zero_imp (p : Fin m → ℤ) (j σ : ℕ) (b : Fin m → ℕ) (h : ℕ)
    (α : Fin m → ℕ) (hne : pureEntry p j σ b h α ≠ 0) : σ ≤ h ∧ ∀ i, b i ≤ α i := by
  unfold pureEntry at hne
  have h1 : (h.choose σ : GaussianInt) ≠ 0 := by
    intro h0
    apply hne
    rw [h0, zero_mul, zero_mul]
  have h2 : (∏ i, ((α i).choose (b i) : GaussianInt)) ≠ 0 := by
    intro h0
    apply hne
    rw [h0, mul_zero, zero_mul]
  constructor
  · by_contra hlt
    push Not at hlt
    apply h1
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
  · intro i
    by_contra hlt
    push Not at hlt
    apply h2
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]

/-- The expansion scalar as a Gaussian integer. -/
noncomputable def expansionScalarInt (T e : Fin m → ℕ) (s : ℕ) (β : Fin m → ℕ) (σ : ℕ)
    (k : ∀ i, Fin (e i + 1)) : GaussianInt :=
  (RingHom.mem_range.mp (expansionScalar_mem T e s β σ (fun i => (k i : ℕ))
    (fun i => Nat.lt_succ_iff.mp (k i).isLt))).choose

theorem expansionScalarInt_cast (T e : Fin m → ℕ) (s : ℕ) (β : Fin m → ℕ) (σ : ℕ)
    (k : ∀ i, Fin (e i + 1)) :
    ((expansionScalarInt T e s β σ k : GaussianInt) : ℂ) =
      expansionScalar T e s β σ (fun i => (k i : ℕ)) :=
  (RingHom.mem_range.mp (expansionScalar_mem T e s β σ (fun i => (k i : ℕ))
    (fun i => Nat.lt_succ_iff.mp (k i).isLt))).choose_spec

/-- The exponent attached to a shift `k` is at least the shifted weight, up to rounding.
This is Step 6 of Lemma C for a single row. -/
theorem shift_log_cost_lower (q : Fin m → ℕ) (g : ℕ) (n : Fin m → ℕ)
    (hqg : ∀ i, q i = g ^ n i) (hq : ∀ i, 2 ≤ q i) (β k : Fin m → ℕ) {wmin H : ℝ}
    (hmin : 0 < wmin) (hwmin : ∀ i, wmin ≤ logWeights q i)
    (hbudget : ∑ i, logWeights q i * ((β i + k i : ℕ) : ℝ) ≤ H) :
    (∑ i, logWeights q i * ((β i + k i : ℕ) : ℝ)) - (∑ i, (β i : ℝ) * logWeights q i) -
        H / wmin ≤ ((∑ i, n i * k i : ℕ) : ℝ) * Real.log g := by
  have hlogq : ∀ i, Real.log (q i) = (n i : ℝ) * Real.log g := by
    intro i
    rw [hqg i, Nat.cast_pow, Real.log_pow]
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
  have hmain : (∑ i, (k i : ℝ) * (logWeights q i - 1)) ≤
      ((∑ i, n i * k i : ℕ) : ℝ) * Real.log g := by
    rw [Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [Nat.cast_mul, mul_comm (n i : ℝ), mul_assoc, ← hlogq i]
    exact mul_le_mul_of_nonneg_left (hceil i) (Nat.cast_nonneg _)
  have hsplit : (∑ i, (k i : ℝ) * (logWeights q i - 1)) =
      (∑ i, logWeights q i * ((β i + k i : ℕ) : ℝ)) - (∑ i, (β i : ℝ) * logWeights q i) -
        ∑ i, (k i : ℝ) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  linarith

variable {K : ℕ} {w0 v0 θ F H : ℝ}

/-- Number of labels `(j, σ, b)` with `j < K`, `σ ≤ ⌊H / w0⌋` and `b` of weight at most `A' * H`.
This is `C_{A'}(H)` in `HANDOFF.md`. -/
noncomputable def lowLabelCount (K : ℕ) (w0 : ℝ) (q : Fin m → ℕ) (A' H : ℝ) : ℕ :=
  K * (⌊H / w0⌋₊ + 1) * (realWeightedSimplex (logWeights q) (A' * H)).card

/-- Row expansion of the cleared selected minor, with the denominators written as powers of the
common base `g`. -/
theorem cleared_selectedMinor_expansion (p : Fin m → ℤ) (q : Fin m → ℕ) (g : ℕ)
    (n : Fin m → ℕ) (hqg : ∀ i, q i = g ^ n i) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (selection : InterpolationMatrix.Row K v0 θ (logWeights q) H →
      InterpolationMatrix.Column w0 (logWeights q) H)
    (ρ σ : InterpolationMatrix.Row K v0 θ (logWeights q) H) :
    (denominator q (truncationOrders q F v0) H : ℂ) *
      (rowScale q (fun i => ρ.2.1 i.succ) : ℂ) *
        ((columnScale q (fun i => (selection σ).1 i.succ) : ℂ) *
          selectedMinor K w0 v0 θ F H p q selection ρ σ) =
    ∑ t : Fin (ρ.2.1 0 + 1) × (∀ i : Fin m, Fin (⌊H / logWeights q i⌋₊ + 1)),
      ((g : ℂ) ^ (∑ i, n i * (t.2 i : ℕ)) *
        ((expansionScalarInt (truncationOrders q F v0) (fun i => ⌊H / logWeights q i⌋₊)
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
  have hpow : (∏ i, (q i : ℂ) ^ (k i : ℕ)) = (g : ℂ) ^ (∑ i, n i * (k i : ℕ)) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro i _
    rw [hqg i, Nat.cast_pow, ← pow_mul]
  rw [hpow, expansionScalarInt_cast]

/-- **Lemma C, clearing form.** With all denominators powers of one base, the clearing bound of
`MatrixArithmetic.selectedMinor_clearing_bound` improves by the counting term. -/
theorem selectedMinor_sameBase_clearing_bound (p : Fin m → ℤ) (q : Fin m → ℕ) (g : ℕ)
    (hg : 1 ≤ g) (n : Fin m → ℕ) (hqg : ∀ i, q i = g ^ n i) (hq : ∀ i, 2 ≤ q i)
    (hw0 : 0 < w0) (hH : 0 < H) {wmin A' : ℝ} (hmin : 0 < wmin)
    (hwmin : ∀ i, wmin ≤ logWeights q i) (hA' : 0 ≤ A')
    (selection : InterpolationMatrix.Row K v0 θ (logWeights q) H →
      InterpolationMatrix.Column w0 (logWeights q) H)
    (hdet : (selectedMinor K w0 v0 θ F H p q selection).det ≠ 0) :
    (A' * H * ((Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ) -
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
    (A' * H * ((Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ) -
        lowLabelCount K w0 q A' H) - rowWeightedSum K v0 θ q H -
        (Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ) * (H / wmin))
    (fun ρ (t : Fin (ρ.2.1 0 + 1) × (∀ i : Fin m, Fin (⌊H / logWeights q i⌋₊ + 1))) =>
      ∑ i, n i * (t.2 i : ℕ))
    (fun ρ t => expansionScalarInt (truncationOrders q F v0) (fun i => ⌊H / logWeights q i⌋₊)
      (ρ.2.1 0) (fun i => ρ.2.1 i.succ) t.1 t.2)
    (fun ρ t σ => pureEntry p ρ.1.val t.1 (fun i => ρ.2.1 i.succ + (t.2 i : ℕ))
      ((selection σ).1 0) (fun i => (selection σ).1 i.succ))
    (fun ρ σ => by
      rw [Complex.ofReal_mul]
      exact cleared_selectedMinor_expansion p q g n hqg hq hw0 selection ρ σ)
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
        W (label ρ) - (∑ i, (ρ.2.1 i.succ : ℝ) * logWeights q i) - H / wmin ≤
          ((∑ i, n i * ((f ρ).2 i : ℕ) : ℕ) : ℝ) * Real.log g := fun ρ =>
      shift_log_cost_lower q g n hqg hq (fun i => ρ.2.1 i.succ) (fun i => ((f ρ).2 i : ℕ))
        hmin hwmin (hrow ρ).2
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun ρ _ => hper ρ)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      at hsum
    rw [Nat.cast_sum, Finset.sum_mul]
    unfold rowWeightedSum
    linarith

/-- **Lemma C, finite form.** The same-base arithmetic lower bound for one degree `H`:
OpenAI's main term `-(1 - meanRowWeight)` is replaced by `-(1 - A' * (1 - lowLabelCount / M))`,
at the cost of one extra `1 / wmin` in the error. -/
theorem selectedMinor_sameBase_arithmetic_lower_bound {wmin A' : ℝ}
    (p : Fin m → ℤ) (q : Fin m → ℕ) (g : ℕ) (hg : 1 ≤ g) (n : Fin m → ℕ)
    (hqg : ∀ i, q i = g ^ n i) (hq : ∀ i, 2 ≤ q i)
    (hK : 0 < K) (hw0 : 0 < w0) (hv0 : 0 < v0) (hθ : 0 < θ)
    (hF : 0 ≤ F) (hH : 0 < H) (hmin : 0 < wmin)
    (hwmin : ∀ i, wmin ≤ logWeights q i) (hA' : 0 ≤ A')
    (selection : InterpolationMatrix.Row K v0 θ (logWeights q) H →
      InterpolationMatrix.Column w0 (logWeights q) H)
    (hdet : (selectedMinor K w0 v0 θ F H p q selection).det ≠ 0) :
    -(1 - A' * (1 - (lowLabelCount K w0 q A' H : ℝ) /
        (Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ))) -
      (Arithmetic.lcmConstant * F * m / v0 +
        Arithmetic.lcmConstant * ∑ i, 1 / logWeights q i + (θ / wmin + 1 / wmin)) ≤
      Real.log ‖(selectedMinor K w0 v0 θ F H p q selection).det‖ /
        ((Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ) * H) := by
  have hw : ∀ i, 0 < logWeights q i := fun i => ceil_log_weight_pos (hq i)
  have hM : 0 < (Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ) := by
    exact_mod_cast actual_row_card_pos hK hv0 hθ hH hw
  have hclear := selectedMinor_sameBase_clearing_bound p q g hg n hqg hq hw0 hH hmin hwmin
    hA' selection hdet
  have hrow (ρ : InterpolationMatrix.Row K v0 θ (logWeights q) H) :=
    Arithmetic.row_log_cost_lower Finset.univ (fun i => ρ.2.1 i.succ) q
      wmin (H * θ) hmin (fun i _ => hwmin i) (row_weighted_cost_le hv0 hθ hw ρ)
  have hr := Finset.sum_le_sum (s := Finset.univ) (fun ρ _ => hrow ρ)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hr
  have hrow' : rowWeightedSum K v0 θ q H -
      (Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ) * (H * θ / wmin) ≤
      rowCost K v0 θ q H := by
    simpa only [rowWeightedSum, rowCost, logWeights] using hr
  have hfinal := Arithmetic.normalized_arithmetic_bound
    (Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ) H
    (A' * (1 - (lowLabelCount K w0 q A' H : ℝ) /
      (Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ)))
    (Arithmetic.lcmConstant * F * m / v0 + Arithmetic.lcmConstant * ∑ i, 1 / logWeights q i)
    (θ / wmin + 1 / wmin)
    (Real.log (denominator q (truncationOrders q F v0) H))
    (columnCost q selection)
    (rowCost K v0 θ q H + (A' * H *
      ((Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ) -
        lowLabelCount K w0 q A' H) - rowWeightedSum K v0 θ q H -
        (Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ) * (H / wmin)))
    (Real.log ‖(selectedMinor K w0 v0 θ F H p q selection).det‖)
    hM hH (by linarith) (log_denominator_le F v0 H hF hv0 hH hw)
    (selected_column_log_cost_le q hq hw0 selection) ?_
  · linarith
  · have hid : (Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ) * H *
        (A' * (1 - (lowLabelCount K w0 q A' H : ℝ) /
          (Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ))) =
        A' * H * ((Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ) -
          lowLabelCount K w0 q A' H) := by
      field_simp
    have hid2 : (Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ) * H *
        (θ / wmin + 1 / wmin) =
        (Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ) *
          (H * θ / wmin) +
        (Fintype.card (InterpolationMatrix.Row K v0 θ (logWeights q) H) : ℝ) * (H / wmin) := by
      ring
    rw [hid, hid2]
    linarith

end SameBase

end PiExponent

end OAI
