import LowerClearing

namespace PiClose

open scoped BigOperators
open OAI.PiExponent
open SameBase

variable {m : ℕ}

def lowerLCM (T : Fin m → ℕ) (i : Fin m) : ℕ := Nat.lcmUpto (T i - 1)

theorem lowerLCM_pos (T : Fin m → ℕ) (i : Fin m) : 0 < lowerLCM T i :=
  Nat.pos_of_ne_zero (Nat.lcmUpto_ne_zero _)

theorem lower_sharp_log_mem (T : ℕ) :
    Polynomial.C (Nat.lcmUpto (T - 1) : ℂ) * InterpolationMatrix.truncatedLog T ∈
      (Polynomial.mapRingHom GaussianInt.toComplex).range := by
  apply (Polynomial.mem_map_range GaussianInt.toComplex).mpr
  intro k
  rw [Polynomial.coeff_C_mul, InterpolationMatrix.truncatedLog, PowerSeries.coeff_trunc]
  split_ifs with hk
  · exact Arithmetic.lcm_mul_log_coeff_gaussian _ _ (by omega)
  · simp

theorem lower_scalar_mem (T : Fin m → ℕ) (s : ℕ) (β : Fin m → ℕ) (t : ℕ)
    (k : Fin m → ℕ) :
    (lowerDenom (lowerLCM T) k : ℂ) * (∏ i, ((β i + k i).choose (k i) : ℂ)) *
      (∏ i, InterpolationMatrix.truncatedLog (T i) ^ k i).coeff (s - t) ∈
      GaussianInt.toComplex.range := by
  have h := Arithmetic.common_denominator_coeff_gaussian Finset.univ (lowerLCM T) k k
    (fun i => InterpolationMatrix.truncatedLog (T i)) 1 (fun _ _ => le_rfl)
    (fun i _ => lower_sharp_log_mem (T i)) (s - t)
  rw [Polynomial.map_one, one_mul] at h
  have hchoose : (∏ i, ((β i + k i).choose (k i) : ℂ)) ∈ GaussianInt.toComplex.range := by
    apply GaussianInt.toComplex.range.prod_mem
    intro i _
    exact ⟨((β i + k i).choose (k i) : GaussianInt), by simp⟩
  convert GaussianInt.toComplex.range.mul_mem hchoose h using 1
  rw [lowerDenom, Complex.ofReal_prod]
  simp only [Complex.ofReal_pow, Complex.ofReal_natCast]
  ring

noncomputable def lowerScalar (T : Fin m → ℕ) (s : ℕ) (β : Fin m → ℕ) (t : ℕ)
    (k : Fin m → ℕ) : GaussianInt :=
  (RingHom.mem_range.mp (lower_scalar_mem T s β t k)).choose

theorem lowerScalar_cast (T : Fin m → ℕ) (s : ℕ) (β : Fin m → ℕ) (t : ℕ)
    (k : Fin m → ℕ) :
    (lowerScalar T s β t k : ℂ) =
      (lowerDenom (lowerLCM T) k : ℂ) * (∏ i, ((β i + k i).choose (k i) : ℂ)) *
        (∏ i, InterpolationMatrix.truncatedLog (T i) ^ k i).coeff (s - t) :=
  (RingHom.mem_range.mp (lower_scalar_mem T s β t k)).choose_spec

abbrev LowerChoice (d : Fin m → ℕ) (s : ℕ) :=
  Fin (s + 1) × (∀ i : Fin m, Fin (d i + 1))

theorem lower_scaled_entry_expansion (T q c n d : Fin m → ℕ)
    (p : Fin m → ℤ) (g : ℕ) (hq : ∀ i, 0 < q i) (hqg : ∀ i, q i = c i * g ^ n i)
    (j s l : ℕ) (β α : Fin m → ℕ) (hα : ∀ i, α i ≤ d i) :
    (MatrixArithmetic.rowScale q β : ℂ) *
        ((MatrixArithmetic.columnScale q α : ℂ) *
          InterpolationMatrix.entry (MatrixArithmetic.rationalCenters p q)
            (fun i => InterpolationMatrix.truncatedLog (T i)) j s β l α) =
      ∑ t : LowerChoice d s,
        ((g : ℂ) ^ (∑ i, n i * (t.2 i : ℕ)) *
          ((((∏ i, (c i : GaussianInt) ^ (t.2 i : ℕ)) *
            lowerScalar T s β t.1 (fun i => (t.2 i : ℕ))) : GaussianInt) : ℂ) /
          (lowerDenom (lowerLCM T) (fun i => (t.2 i : ℕ)) : ℂ)) *
          (pureEntry p j t.1 (fun i => β i + t.2 i) l α : ℂ) := by
  classical
  let D : ℂ := ∏ i, (Nat.lcmUpto (T i) : ℂ) ^ d i
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    pow_ne_zero _ (by exact_mod_cast Nat.lcmUpto_ne_zero (T i))
  have he := cleared_entry_expansion T q d p (fun i => (hq i).ne') j s l β α hα
  rw [Fintype.sum_prod_type]
  apply mul_left_cancel₀ hD
  rw [Finset.mul_sum]
  have hleft : D *
        ((MatrixArithmetic.rowScale q β : ℂ) *
          ((MatrixArithmetic.columnScale q α : ℂ) *
            InterpolationMatrix.entry (MatrixArithmetic.rationalCenters p q)
              (fun i => InterpolationMatrix.truncatedLog (T i)) j s β l α)) =
      D * (∏ i, (q i : ℂ) ^ α i) / (∏ i, (q i : ℂ) ^ β i) *
        InterpolationMatrix.entry (fun i => 2 * Complex.I * (p i : ℂ) / (q i : ℂ))
          (fun i => InterpolationMatrix.truncatedLog (T i)) j s β l α := by
    simp only [MatrixArithmetic.rowScale, MatrixArithmetic.columnScale,
      Complex.ofReal_inv, Complex.ofReal_prod,
      Complex.ofReal_pow, Complex.ofReal_natCast]
    rw [show MatrixArithmetic.rationalCenters p q = (fun i => 2 * Complex.I * (p i : ℂ) / (q i : ℂ)) from rfl]
    ring
  rw [hleft, he]
  apply Finset.sum_congr rfl
  intro t0 _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k0 _
  let t : LowerChoice d s := (t0, k0)
  have hqpow : (∏ i, (q i : ℂ) ^ (t.2 i : ℕ)) =
      (g : ℂ) ^ (∑ i, n i * (t.2 i : ℕ)) * (∏ i, (c i : ℂ) ^ (t.2 i : ℕ)) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [hqg i, Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul, mul_comm]
  have hdk : (lowerDenom (lowerLCM T) (fun i => (t.2 i : ℕ)) : ℂ) ≠ 0 := by
    exact_mod_cast (lowerDenom_pos _ _ (lowerLCM_pos T)).ne'
  dsimp only [t] at hqpow hdk
  rw [hqpow, map_mul, lowerScalar_cast]
  simp only [map_prod, map_pow, map_natCast, expansionScalar]
  dsimp only [D]
  field_simp [hdk]

end PiClose



