import BasesAuxiliary

namespace PiClose

open scoped BigOperators

/-- A finite set indexing all possible sums of marked centre labels.
The zero-weight conditions can be imposed on this whole interval. -/
abbrev BasesImageCentre (n K : ℕ) := Fin (n * (K - 1) + 1)

def basesCentreSum {n K : ℕ} (j : Fin n → Fin K) : BasesImageCentre n K :=
  ⟨∑ k, (j k).val, Nat.lt_succ_of_le (by
    calc
      _ ≤ ∑ _ : Fin n, (K - 1) := Finset.sum_le_sum (fun k _ => by
        have hk := (j k).isLt
        omega)
      _ = _ := by simp)⟩

theorem basesImageCentre_card_le {n K : ℕ} (hn : 0 < n) (hK : 0 < K) :
    Fintype.card (BasesImageCentre n K) ≤ n * K := by
  rw [Fintype.card_fin, ← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hK.ne'), Nat.mul_add]
  have h : 1 ≤ n := hn
  simpa using Nat.add_le_add_left h (n * (K - 1))

theorem basesCentreSum_translate {n K : ℕ} (j₀ : Fin K) (js : Fin n → Fin K) (a : ℂ) :
    (∑ k, (((js k).val : ℂ) - (j₀.val : ℂ)) * a) =
      (((basesCentreSum js).val : ℂ) - (n : ℂ) * (j₀.val : ℂ)) * a := by
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  simp only [basesCentreSum, Nat.cast_sum]

theorem basesCentreSum_zero_of_missing {n K : ℕ} (j₀ : Fin K) (js : Fin n → Fin K)
    (a : ℂ) (ha : a ≠ 0)
    (hzero : (∑ k, (((js k).val : ℂ) - (j₀.val : ℂ)) * a) = 0) :
    (basesCentreSum js).val = n * j₀.val := by
  rw [basesCentreSum_translate] at hzero
  have h := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right ha)
  exact_mod_cast h

theorem basesExtraWeight_eq_complete {m : ℕ} (u x : Fin m → ℚ) (κ : ℚ) :
    basesExtraWeight u x κ Finset.univ = κ := by
  simp [basesExtraWeight]

theorem basesExtraWeight_eq_missing {m : ℕ} (u x : Fin m → ℚ) (κ : ℚ)
    (I : Finset (Fin m)) (h : (Finset.univ \ I).Nonempty) :
    basesExtraWeight u x κ I = u ((Finset.univ \ I).max' h) * x ((Finset.univ \ I).max' h) :=
  dite_eq_left h

#print axioms basesImageCentre_card_le
#print axioms basesCentreSum_translate

end PiClose
