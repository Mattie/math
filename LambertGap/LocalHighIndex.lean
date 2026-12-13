module

public import LambertGap.LocalPoleBound

@[expose] public section

/-! Clearing poles by scaling each high row and column once. -/

namespace LambertGap.RootLocal

open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

private theorem reciprocal_mem_range {ζ : K} {e k : ℕ} (hζ : IsPrimitiveRoot ζ e)
    (hz : ζ ≠ 0) (hk : 0 < k) (hke : k < e) :
    1 / (1 - (intoLaurent K (base ζ)) ^ k) ∈ (intoLaurent K).range := by
  let d : PowerSeries K := 1 - base ζ ^ k
  have hpow : ζ ^ k ≠ 1 := by
    intro h
    exact (not_le_of_gt hke) (Nat.le_of_dvd hk ((hζ.pow_eq_one_iff_dvd k).mp h))
  have hd : IsUnit d := PowerSeries.isUnit_iff_constantCoeff.mpr (by
    simpa [d, sub_ne_zero] using hpow.symm)
  let u := hd.unit
  have hu : (u : PowerSeries K) = d := hd.unit_spec
  refine ⟨(↑(u⁻¹) : PowerSeries K), ?_⟩
  have hmap : intoLaurent K d = 1 - (intoLaurent K (base ζ)) ^ k := by simp [d]
  apply (eq_div_iff (one_sub_base_pow_ne_zero hz hk)).mpr
  rw [← hmap, ← map_mul, ← hu, Units.inv_mul, map_one]

private theorem small_core_mem_range {ζ : K} {e : ℕ} (hζ : IsPrimitiveRoot ζ e)
    (hz : ζ ≠ 0) (Y : K) {s t : ℕ} (hs : s < e) (ht : t < e) :
    coreEntry (intoLaurent K (base ζ)) (intoLaurent K (PowerSeries.C Y)) s t ∈
      (intoLaurent K).range := by
  let R := (intoLaurent K).range
  have hp : intoLaurent K (base ζ) ∈ R := ⟨base ζ, rfl⟩
  have hY : intoLaurent K (PowerSeries.C Y) ∈ R := ⟨PowerSeries.C Y, rfl⟩
  unfold coreEntry
  refine R.add_mem (R.mul_mem (R.pow_mem hp _) (R.add_mem hY (R.sum_mem ?_))) (R.sum_mem ?_)
  · intro l hl
    have hl' := Finset.mem_range.mp hl
    exact reciprocal_mem_range hζ hz (Nat.succ_pos _) (by omega)
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [div_eq_mul_inv]
    exact R.mul_mem (R.pow_mem hp _) (by
      simpa only [one_div] using
        reciprocal_mem_range (k := t - j) hζ hz (by omega) (by omega))

private def indexFactor (K : Type*) [Field K] (e : ℕ) (i : ℤ) : LaurentSeries K :=
  if (e : ℤ) ≤ i then uniformizer K else 1

omit [CharZero K] in
private theorem indexFactor_mem (e : ℕ) (i : ℤ) :
    indexFactor K e i ∈ (intoLaurent K).range := by
  unfold indexFactor
  split
  · exact ⟨PowerSeries.X, rfl⟩
  · exact (intoLaurent K).range.one_mem

private theorem scaledEntry_mem_range {ζ : K} {e : ℕ} (he : 0 < e) (hζ : IsPrimitiveRoot ζ e)
    (Y : K) (s t : ℤ) :
    indexFactor K e t * (indexFactor K e s *
      borderedEntry (intoLaurent K (base ζ)) (intoLaurent K (PowerSeries.C Y)) s t) ∈
        (intoLaurent K).range := by
  let hz := hζ.ne_zero he.ne'
  let R := (intoLaurent K).range
  let p := intoLaurent K (base ζ)
  let y := intoLaurent K (PowerSeries.C Y)
  have hRow := indexFactor_mem (K := K) e s
  have hCol := indexFactor_mem (K := K) e t
  change indexFactor K e t * (indexFactor K e s * borderedEntry p y s t) ∈ R
  have hpow (i : ℤ) : p ^ i ∈ R := ⟨node hz i, intoLaurent_baseUnit_zpow hz i⟩
  by_cases hs : s < 0
  · apply R.mul_mem hCol (R.mul_mem hRow ?_)
    by_cases ht : t < 0
    · simpa only [borderedEntry, hs, ht, ite_true] using R.zero_mem
    · simpa only [borderedEntry, hs, ht, ite_true, ite_false] using hpow (s * t)
  by_cases ht : t < 0
  · apply R.mul_mem hCol (R.mul_mem hRow ?_)
    simpa only [borderedEntry, hs, ht, ite_true, ite_false] using hpow (s * t)
  have hnn := And.intro (le_of_not_gt hs) (le_of_not_gt ht)
  have hcore : uniformizer K * borderedEntry p y s t ∈ R := by
    have hscaled : scaledCoreEntry p y (uniformizer K) s t =
        uniformizer K * borderedEntry p y s t := by
      simp only [scaledCoreEntry, borderedEntry, hs, ht, ite_false, ite_eq_left hnn]
    rw [← hscaled]
    exact ⟨_, intoLaurent_twoFamilies hz Y 0 s t (by simpa using hnn.2)⟩
  by_cases hhighRow : (e : ℤ) ≤ s
  · simpa only [indexFactor, ite_eq_left hhighRow] using R.mul_mem hCol hcore
  by_cases hhighCol : (e : ℤ) ≤ t
  · simpa only [indexFactor, ite_eq_right hhighRow, ite_eq_left hhighCol, one_mul] using hcore
  have hs' : s.toNat < e := by omega
  have ht' : t.toNat < e := by omega
  apply R.mul_mem hCol (R.mul_mem hRow ?_)
  simpa only [borderedEntry, hs, ht, ite_false, p, y] using small_core_mem_range hζ hz Y hs' ht'

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] [DecidableEq ι] in
private theorem prod_indexFactor (e : ℕ) (indices : ι → ℤ) :
    (∏ i, indexFactor K e (indices i)) =
      uniformizer K ^ (Finset.univ.filter (fun i => (e : ℤ) ≤ indices i)).card := by
  simp only [indexFactor, ← Finset.prod_filter, Finset.prod_const]

/-- Number of rows and columns which can contain a pole at this root order. -/
def highIndexCount (rows cols : ι → ℤ) (e : ℕ) : ℕ :=
  (Finset.univ.filter (fun i => (e : ℤ) ≤ rows i)).card +
    (Finset.univ.filter (fun j => (e : ℤ) ≤ cols j)).card

theorem clears_highIndex {ζ : K} {e : ℕ} (he : 0 < e) (hζ : IsPrimitiveRoot ζ e)
    (Y : K) (rows cols : ι → ℤ) :
    Clears (highIndexCount rows cols e : ℤ) (determinantAtRoot ζ Y rows cols) := by
  let A : Matrix ι ι (LaurentSeries K) := Matrix.of fun i j =>
    borderedEntry (intoLaurent K (base ζ)) (intoLaurent K (PowerSeries.C Y)) (rows i) (cols j)
  let B : Matrix ι ι (PowerSeries K) := Matrix.of fun i j =>
    (scaledEntry_mem_range he hζ Y (rows i) (cols j)).choose
  have hB : (intoLaurent K).mapMatrix B = Matrix.of (fun i j =>
      indexFactor K e (cols j) * (indexFactor K e (rows i) * A i j)) := by
    apply Matrix.ext
    intro i j
    exact (scaledEntry_mem_range he hζ Y (rows i) (cols j)).choose_spec
  refine ⟨B.det, ?_⟩
  change _ = uniformizer K ^ (highIndexCount rows cols e : ℤ) * A.det
  rw [RingHom.map_det, hB]
  let rowScaled : Matrix ι ι (LaurentSeries K) :=
    Matrix.of fun i j => indexFactor K e (rows i) * A i j
  change (Matrix.of fun i j => indexFactor K e (cols j) * rowScaled i j).det = _
  rw [Matrix.det_mul_row (fun j => indexFactor K e (cols j)) rowScaled,
    show rowScaled.det = _ from Matrix.det_mul_column (fun i => indexFactor K e (rows i)) A,
    prod_indexFactor, prod_indexFactor, zpow_natCast, highIndexCount, pow_add]
  ac_rfl

/-- The paper's signed allowance, using the high-index, row, and column bounds. -/
def signedAllowance (rows cols : ι → ℤ) (e : ℕ) : ℤ :=
  min (highIndexCount rows cols e : ℤ)
    (min ((coreHeight rows cols : ℤ) - collisionCount rows e)
      ((coreHeight rows cols : ℤ) - collisionCount cols e))

/-- The signed minimum of the three allowances clears the local determinant. -/
theorem clears_signedAllowance {ζ : K} {e : ℕ} (he : 0 < e) (hζ : IsPrimitiveRoot ζ e)
    (Y : K) (rows cols : ι → ℤ) (mR mC : ℕ)
    (hrows : ∀ i, -(mR : ℤ) ≤ rows i) (hcols : ∀ j, -(mC : ℤ) ≤ cols j) :
    Clears (signedAllowance rows cols e) (determinantAtRoot ζ Y rows cols) := by
  unfold signedAllowance
  rcases min_choice (highIndexCount rows cols e : ℤ)
    (min ((coreHeight rows cols : ℤ) - collisionCount rows e)
      ((coreHeight rows cols : ℤ) - collisionCount cols e)) with h | h
  · rw [h]
    exact clears_highIndex he hζ Y rows cols
  · rw [h]
    rcases min_choice ((coreHeight rows cols : ℤ) - collisionCount rows e)
      ((coreHeight rows cols : ℤ) - collisionCount cols e) with h' | h'
    · rw [h']
      exact clears_rowCollision he hζ Y rows cols mC hcols
    · rw [h']
      exact clears_columnCollision he hζ Y rows cols mR hrows

end

end LambertGap.RootLocal
