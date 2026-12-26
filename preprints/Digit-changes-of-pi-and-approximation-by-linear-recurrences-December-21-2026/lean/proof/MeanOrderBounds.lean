import MeanOrder

namespace PiClose

noncomputable section

open scoped BigOperators

variable {n K : ℕ} {v w : Fin n → ℚ} {a : Fin n → ℂ}

def meanOrder (a : Fin n → ℂ) (K : ℕ) (v : Fin n → ℚ)
    (D : ℕ) (u : Fin n → ℕ) (d : MeanExp w) : ℚ :=
  (meanOrderIndex a K v D u d : ℚ) / D

theorem meanOrder_nonneg {D : ℕ} {u : Fin n → ℕ} (d : MeanExp w) :
    0 ≤ meanOrder a K v D u d := by unfold meanOrder; positivity

theorem meanOrder_add_le {D : ℕ} {u : Fin n → ℕ}
    (hD : 0 < D) (hu : ∀ i, v i = (u i : ℚ) / (D : ℚ))
    (hv : ∀ i, 0 ≤ v i) (hK : 0 < K) (hw : ∀ i, 0 < w i)
    (d e : MeanExp w) :
    meanOrder a K v D u d + meanOrder a K v D u e ≤ meanOrder a K v D u (d + e) :=
  (meanOrderIndex_iff hD hu hv hK hw (d + e) _).mp
    ((meanOrderIndex_attained hv d).mul (meanOrderIndex_attained hv e))

theorem meanOrder_increment_le {D : ℕ} {u : Fin n → ℕ}
    (hD : 0 < D) (hu : ∀ i, v i = (u i : ℚ) / (D : ℚ))
    (hv : ∀ i, 0 ≤ v i) (hK : 0 < K) (hw : ∀ i, 0 < w i)
    (d : MeanExp w) (i : Fin n) (r : ℕ) :
    meanOrder a K v D u (d + MeanExp.ofExponent (Finsupp.single i r)) -
      meanOrder a K v D u d ≤ v i * r := by
  have h := ordinaryLeadingRelation_iterated_derivative i r
    (meanOrderIndex_attained (a := a) (K := K) (D := D) (u := u) hv
      (d + MeanExp.ofExponent (Finsupp.single i r)))
  have h' : meanOrder a K v D u (d + MeanExp.ofExponent (Finsupp.single i r)) - v i * r ≤
      meanOrder a K v D u d :=
    (meanOrderIndex_iff hD hu hv hK hw _ _).mp h
  linarith

theorem meanOrder_degree_lower {D : ℕ} {u : Fin n → ℕ} {c : ℝ}
    (hD : 0 < D) (hu : ∀ i, v i = (u i : ℚ) / (D : ℚ))
    (hv : ∀ i, 0 < v i) (hK : 0 < K) (hw : ∀ i, 0 < w i) (hc : 0 < c)
    (h : MeanInterpolation (meanOrdinaryJet (K := K) a) v w c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : MeanExp w,
      (jetWeight w d.exponent : ℝ) / c - C ≤ (meanOrder a K v D u d : ℝ) := by
  obtain ⟨B, hB⟩ := h.max_degree
  obtain ⟨b⟩ := h.exists_basis hv hw
  refine ⟨max (B / c) 0, le_max_right _ _, fun d => ?_⟩
  suffices h' : (jetWeight w d.exponent : ℝ) / c - B / c ≤ (meanOrder a K v D u d : ℝ) by
    exact (sub_le_sub_left (le_max_left _ _) _).trans h'
  by_contra! hcontra
  obtain ⟨T, hT₀, hT₁⟩ := exists_rat_btwn hcontra
  have hT : meanOrder a K v D u d < T := by exact_mod_cast hT₀
  have hmem := (meanOrderIndex_columns_iff hD hu (fun i => (hv i).le) hK hw (b T) d).mpr hT
  have hTpos := (meanOrder_nonneg d).trans_lt hT
  have hle := hB T hTpos.le (b T) d hmem
  rw [← sub_div, lt_div_iff₀ hc] at hT₁
  linarith

theorem meanOrder_increment_ge {D : ℕ} {u : Fin n → ℕ} {c C : ℝ}
    (hD : 0 < D) (hu : ∀ i, v i = (u i : ℚ) / (D : ℚ))
    (hv : ∀ i, 0 ≤ v i) (hK : 0 < K) (hw : ∀ i, 0 < w i)
    (hl : ∀ d : MeanExp w,
      (jetWeight w d.exponent : ℝ) / c - C ≤ (meanOrder a K v D u d : ℝ))
    (d : MeanExp w) (i : Fin n) (r : ℕ) :
    (w i : ℝ) * r / c - C ≤
      (meanOrder a K v D u (d + MeanExp.ofExponent (Finsupp.single i r)) : ℝ) -
        (meanOrder a K v D u d : ℝ) := by
  let e : MeanExp w := MeanExp.ofExponent (Finsupp.single i r)
  have h₁ := hl e
  change (jetWeight w (Finsupp.single i r) : ℝ) / c - C ≤ _ at h₁
  rw [jetWeight_single, Rat.cast_mul, Rat.cast_natCast] at h₁
  have h₂ := meanOrder_add_le (a := a) hD hu hv hK hw d e
  have h₃ : (meanOrder a K v D u d : ℝ) + (meanOrder a K v D u e : ℝ) ≤
      (meanOrder a K v D u (d + e) : ℝ) := by exact_mod_cast h₂
  exact h₁.trans ((le_sub_iff_add_le).mpr (by simpa [add_comm] using h₃))

end

end PiClose
