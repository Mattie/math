module

public import LambertGap.RationalLocal

@[expose] public section

/-! An augmented rectangular factorization for the nonnegative core. -/
namespace LambertGap.Origin

open scoped BigOperators
open RootLocal

noncomputable section

variable {ι : Type*} {K : Type*} [Field K]

/-- The diagonal factor multiplying the geometric row with label `s`. -/
def rowFactor (Y : K) (s : ℕ) : RatFunc K :=
  RatFunc.C Y + ∑ l ∈ Finset.range s, 1 / (1 - RatFunc.X ^ (l + 1))

/-- The geometric column label attached to an intermediate index. -/
def coreColumnIndex {L : ℕ} (t : ι → ℕ) (a : ι ⊕ Fin L) : ℕ :=
  a.elim t Fin.val

/-- The augmented geometric matrix, with the row factor on the selected columns. -/
def coreLeft (Y : K) (s t : ι → ℕ) (L : ℕ) : Matrix ι (ι ⊕ Fin L) (RatFunc K) :=
  Matrix.of fun i a => match a with
    | .inl j => rowFactor Y (s i) * RatFunc.X ^ (s i * t j)
    | .inr z => RatFunc.X ^ (s i * (z : ℕ))

/-- The identity selector over the triangular geometric matrix. -/
def coreRight (K : Type*) [Field K] [DecidableEq ι] (t : ι → ℕ) (L : ℕ) :
    Matrix (ι ⊕ Fin L) ι (RatFunc K) :=
  Matrix.of fun a j => match a with
    | .inl b => if b = j then 1 else 0
    | .inr z => if (z : ℕ) < t j then 1 / (1 - RatFunc.X ^ (t j - z)) else 0

/-- The rectangular product gives the core on any finite set of nonnegative labels. -/
theorem coreMatrix_eq_mul [Fintype ι] [DecidableEq ι] (Y : K) (s t : ι → ℕ) (L : ℕ)
    (ht : ∀ j, t j ≤ L) :
    (Matrix.of fun i j => coreEntry (RatFunc.X : RatFunc K) (RatFunc.C Y) (s i) (t j)) =
      coreLeft Y s t L * coreRight K t L := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [coreLeft, coreRight, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, coreEntry]
  rw [← rowFactor, mul_comm ((RatFunc.X : RatFunc K) ^ (s i * t j)) (rowFactor Y (s i))]
  congr 1
  let g (z : ℕ) : RatFunc K :=
    if z < t j then RatFunc.X ^ (s i * z) * (1 / (1 - RatFunc.X ^ (t j - z))) else 0
  change (∑ z ∈ Finset.range (t j), _) = ∑ z : Fin L, g (z : ℕ)
  rw [Fin.sum_univ_eq_sum_range]
  have hsum : (∑ z ∈ Finset.range (t j), g z) = ∑ z ∈ Finset.range L, g z :=
    Finset.sum_subset (Finset.range_mono (ht j)) (by
      intro z _ hz
      exact ite_eq_right (fun h => hz (Finset.mem_range.mpr h)))
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro z hz
  simp [g, Finset.mem_range.mp hz, div_eq_mul_inv]

private theorem reciprocal_mem_range {k : ℕ} (hk : 0 < k) :
    rationalAtRoot (0 : K) (1 / (1 - RatFunc.X ^ k)) ∈ (intoLaurent K).range := by
  let d := 1 - (PowerSeries.X : PowerSeries K) ^ k
  have hd : IsUnit d := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [d, hk.ne'])
  let u := hd.unit
  have hu : (u : PowerSeries K) = d := hd.unit_spec
  have hden : rationalAtRoot (0 : K) (1 - RatFunc.X ^ k) = intoLaurent K (u : PowerSeries K) := by
    rw [hu, map_sub, map_one, map_pow, rationalAtRoot_X, show base (0 : K) = PowerSeries.X by
      simp [base]]
    simp only [d, map_sub, map_one, map_pow]
  refine ⟨↑u⁻¹, ?_⟩
  rw [map_div₀, map_one, hden, eq_div_iff (u.isUnit.map (intoLaurent K)).ne_zero,
    ← map_mul, Units.inv_mul, map_one]

/-- The row factor is regular at the origin. -/
theorem orderTop_rowFactor_nonneg (Y : K) (s : ℕ) :
    0 ≤ (rationalAtRoot 0 (rowFactor Y s)).orderTop := by
  have hclear : Clears 0 (rationalAtRoot 0 (rowFactor Y s)) := by
    rw [Clears, zpow_zero, one_mul, rowFactor, map_add, rationalAtRoot_C, map_sum]
    exact add_mem ⟨_, rfl⟩ ((intoLaurent K).range.sum_mem fun l _ =>
      reciprocal_mem_range (Nat.zero_lt_succ l))
  simpa using (clears_iff_le_orderTop _ _).mp hclear

private theorem orderTop_X_pow (K : Type*) [Field K] (k : ℕ) :
    (rationalAtRoot (0 : K) (RatFunc.X ^ k)).orderTop = ((k : ℤ) : WithTop ℤ) := by
  rw [map_pow, rationalAtRoot_X, show base (0 : K) = PowerSeries.X by simp [base], ← map_pow]
  change (HahnSeries.ofPowerSeries ℤ K (PowerSeries.X ^ k)).orderTop = _
  rw [HahnSeries.ofPowerSeries_X_pow, HahnSeries.orderTop_single one_ne_zero]

/-- Every left entry has order at least its geometric exponent. -/
theorem orderTop_coreLeft (Y : K) (s t : ι → ℕ) (L : ℕ) (i : ι) (a : ι ⊕ Fin L) :
    (((s i * coreColumnIndex t a : ℕ) : ℤ) : WithTop ℤ) ≤
      (rationalAtRoot 0 (coreLeft Y s t L i a)).orderTop := by
  cases a with
  | inl j =>
    simp only [coreColumnIndex, Sum.elim_inl, coreLeft, Matrix.of_apply, map_mul,
      HahnSeries.orderTop_mul, orderTop_X_pow]
    simpa only [zero_add] using
      add_le_add_left (orderTop_rowFactor_nonneg Y (s i)) (((s i * t j : ℕ) : ℤ) : WithTop ℤ)
  | inr z => exact (orderTop_X_pow K (s i * z)).ge

end

end LambertGap.Origin
