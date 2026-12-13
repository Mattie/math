module

public import LambertGap.LocalMatrix
public import LambertGap.CoreSymmetry
public import LambertGap.ResidueGain

@[expose] public section

/-! Applying the residue divisor to the Lambert determinant in local coordinates. -/

namespace LambertGap.RootLocal

open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The residue collision saving for an arbitrary finite set of signed labels. -/
def collisionCount (indices : ι → ℤ) (e : ℕ) : ℕ :=
  ∑ r ∈ Finset.range e,
    balancedPairs (Finset.univ.filter fun i => indices i % (e : ℤ) = (r : ℤ)).card

private def residueLabel (e : ℕ) (he : 0 < e) (i : ℤ) : Fin e :=
  ⟨(i % (e : ℤ)).toNat, by
    have hi := Int.emod_lt_of_pos i (by omega : (0 : ℤ) < e)
    omega⟩

private theorem residueLabel_eq_iff (e : ℕ) (he : 0 < e) (i : ℤ) (r : Fin e) :
    residueLabel e he i = r ↔ i % (e : ℤ) = (r : ℤ) := by
  have h := Int.emod_nonneg i (by omega : (e : ℤ) ≠ 0)
  simp only [Fin.ext_iff, residueLabel]
  omega

/-- The local rational function whose pole allowance is under consideration. -/
def determinantAtRoot (ζ Y : K) (rows cols : ι → ℤ) : LaurentSeries K :=
  (Matrix.of fun i j => borderedEntry (intoLaurent K (base ζ))
    (intoLaurent K (PowerSeries.C Y)) (rows i) (cols j)).det

/-- Number of core entries in each nonzero term of the bordered determinant. -/
def coreHeight (rows cols : ι → ℤ) : ℕ :=
  Fintype.card ι - ((Finset.univ.filter (fun i => rows i < 0)).card +
    (Finset.univ.filter (fun j => cols j < 0)).card)

/-- A signed pole allowance. A negative allowance requires vanishing. -/
def Clears (order : ℤ) (value : LaurentSeries K) : Prop :=
  uniformizer K ^ order * value ∈ (intoLaurent K).range

omit [CharZero K] in
private theorem mem_range_iff_coeff_neg (value : LaurentSeries K) :
    value ∈ (intoLaurent K).range ↔ ∀ j : ℤ, j < 0 → value.coeff j = 0 := by
  have hneg (q : PowerSeries K) (j : ℤ) (hj : j < 0) :
      (intoLaurent K q).coeff j = 0 := by
    change (HahnSeries.ofPowerSeries ℤ K q).coeff j = 0
    rw [HahnSeries.ofPowerSeries_apply]
    apply HahnSeries.embDomain_of_notMem_range
    rintro ⟨k, hk⟩
    change (k : ℤ) = j at hk
    omega
  constructor
  · rintro ⟨q, rfl⟩
    exact hneg q
  · intro h
    let q := PowerSeries.mk (fun n => value.coeff (n : ℤ))
    refine ⟨q, HahnSeries.ext (funext fun j => ?_)⟩
    by_cases hj : j < 0
    · exact (hneg q j hj).trans (h j hj).symm
    · lift j to ℕ using (le_of_not_gt hj)
      change (HahnSeries.ofPowerSeries ℤ K q).coeff (j : ℤ) = _
      rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]

omit [CharZero K] in
/-- Clearing by a signed power of the displacement is exactly the signed lower
bound on the Laurent order, including the zero series. -/
theorem clears_iff_le_orderTop (order : ℤ) (value : LaurentSeries K) :
    Clears order value ↔ ((-order : ℤ) : WithTop ℤ) ≤ value.orderTop := by
  have hpow : uniformizer K ^ order = HahnSeries.single order 1 := by
    change HahnSeries.ofPowerSeries ℤ K PowerSeries.X ^ order = _
    rw [HahnSeries.ofPowerSeries_X]
    exact (RatFunc.single_zpow order).symm
  rw [Clears, mem_range_iff_coeff_neg, hpow, HahnSeries.le_orderTop_iff_forall]
  simp only [HahnSeries.coeff_single_mul, one_mul, WithTop.coe_lt_coe]
  constructor
  · intro h j hj
    simpa using h (j + order) (by omega)
  · intro h j hj
    exact h (j - order) (by omega)

/-- At a primitive root, scaling the core produces a determinant divisible by
the uniformizer to the actual row collision count. -/
theorem scaledDeterminant_eq_pow_mul_series {ζ : K} {e : ℕ} (he : 0 < e)
    (hζ : IsPrimitiveRoot ζ e) (Y : K) (rows cols : ι → ℤ)
    (m : ℕ) (hcols : ∀ j, -(m : ℤ) ≤ cols j) :
    ∃ q : PowerSeries K,
      uniformizer K ^ coreHeight rows cols * determinantAtRoot ζ Y rows cols =
        uniformizer K ^ collisionCount rows e * intoLaurent K q := by
  let hz : ζ ≠ 0 := hζ.ne_zero he.ne'
  let M : Matrix ι ι (PowerSeries K) := Matrix.of fun i j =>
    firstRow hz Y m (rows i) * (firstColumn K m (cols j)).eval (node hz (rows i)) +
    secondRow hz m (rows i) * (secondColumn hz m (cols j)).eval (node hz (rows i))
  have hcoll i j (hij : residueLabel e he (rows i) = residueLabel e he (rows j)) :
      (PowerSeries.X : PowerSeries K) ∣ node hz (rows j) - node hz (rows i) := by
    have hi := (residueLabel_eq_iff e he (rows i) (residueLabel e he (rows j))).mp hij
    have hj := (residueLabel_eq_iff e he (rows j) (residueLabel e he (rows j))).mp rfl
    exact X_dvd_baseUnit_zpow_sub hζ hz (hi.trans hj.symm)
  have hcount :
      (∑ r : Fin e, balancedPairs
        (Finset.univ.filter (fun i => residueLabel e he (rows i) = r)).card) =
        collisionCount rows e := by
    rw [collisionCount, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro r _
    simp only [residueLabel_eq_iff]
  have hd := pow_balanced_fibers_dvd_det_two_families
    (residueLabel e he ∘ rows) (node hz ∘ rows) (firstColumn K m ∘ cols)
    (secondColumn hz m ∘ cols) (firstRow hz Y m ∘ rows) (secondRow hz m ∘ rows)
    PowerSeries.X hcoll
  change (PowerSeries.X : PowerSeries K) ^
    (∑ r : Fin e, balancedPairs
      (Finset.univ.filter (fun i => residueLabel e he (rows i) = r)).card) ∣ M.det at hd
  rw [hcount] at hd
  obtain ⟨q, hq⟩ := hd
  have hm : (intoLaurent K).mapMatrix M = Matrix.of (fun i j =>
      scaledCoreEntry (intoLaurent K (base ζ)) (intoLaurent K (PowerSeries.C Y))
        (uniformizer K) (rows i) (cols j)) := by
    apply Matrix.ext
    intro i j
    exact intoLaurent_twoFamilies hz Y m (rows i) (cols j) (hcols j)
  refine ⟨q, ?_⟩
  have h := congrArg (intoLaurent K) hq
  rw [RingHom.map_det, hm, det_scaledCoreEntries] at h
  simpa only [map_mul, map_pow, coreHeight, determinantAtRoot] using h

/-- The signed row allowance `h - C_R(e)` clears the actual local determinant. -/
theorem clears_rowCollision {ζ : K} {e : ℕ} (he : 0 < e) (hζ : IsPrimitiveRoot ζ e)
    (Y : K) (rows cols : ι → ℤ) (m : ℕ) (hcols : ∀ j, -(m : ℤ) ≤ cols j) :
    Clears ((coreHeight rows cols : ℤ) - collisionCount rows e)
      (determinantAtRoot ζ Y rows cols) := by
  obtain ⟨q, hq⟩ := scaledDeterminant_eq_pow_mul_series he hζ Y rows cols m hcols
  refine ⟨q, ?_⟩
  rw [zpow_sub₀ uniformizer_ne_zero, zpow_natCast, zpow_natCast, div_mul_eq_mul_div]
  exact ((div_eq_iff (pow_ne_zero _ uniformizer_ne_zero)).mpr
    (hq.trans (mul_comm _ _))).symm

/-- Exchanging the two label lists transposes the bordered matrix. -/
theorem determinantAtRoot_swap {ζ : K} (hz : ζ ≠ 0) (Y : K) (rows cols : ι → ℤ) :
    determinantAtRoot ζ Y cols rows = determinantAtRoot ζ Y rows cols := by
  unfold determinantAtRoot
  rw [← Matrix.det_transpose (M := Matrix.of fun i j =>
    borderedEntry (intoLaurent K (base ζ)) (intoLaurent K (PowerSeries.C Y))
      (rows i) (cols j))]
  congr 1
  apply Matrix.ext
  intro i j
  exact borderedEntry_symm _ _ (intoLaurent_base_ne_zero hz)
    (fun _ hk => one_sub_base_pow_ne_zero hz hk) (cols i) (rows j)

/-- The signed column allowance `h - C_C(e)` clears the actual local determinant. -/
theorem clears_columnCollision {ζ : K} {e : ℕ} (he : 0 < e) (hζ : IsPrimitiveRoot ζ e)
    (Y : K) (rows cols : ι → ℤ) (m : ℕ) (hrows : ∀ i, -(m : ℤ) ≤ rows i) :
    Clears ((coreHeight rows cols : ℤ) - collisionCount cols e)
      (determinantAtRoot ζ Y rows cols) := by
  simpa only [determinantAtRoot_swap (hζ.ne_zero he.ne') Y rows cols, coreHeight,
    Nat.add_comm] using clears_rowCollision he hζ Y cols rows m hrows

end

end LambertGap.RootLocal
