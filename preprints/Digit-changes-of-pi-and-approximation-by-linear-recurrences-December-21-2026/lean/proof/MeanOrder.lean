import MeanOrdinaryDerivative

namespace PiClose

noncomputable section

open scoped BigOperators

variable {n K : ℕ} {v w : Fin n → ℚ} {a : Fin n → ℂ}

theorem ordinaryLeadingRelation_le_weight (hK : 0 < K) (hw : ∀ i, 0 < w i)
    {d : MeanExp w} {H : ℚ}
    (h : MeanLeadingRelation (meanOrdinaryJet (K := K) a) v H d) :
    H ≤ jetWeight v d.exponent := by
  generalize hd : d.exponent = e at *
  have he : d = MeanExp.ofExponent e := hd
  subst d
  induction e using Finsupp.induction generalizing H with
  | zero =>
    rw [meanJetWeight_zero]
    exact ordinaryLeadingRelation_zero_le hK hw h
  | single_add i r e _ _ ih =>
    have hre : MeanExp.ofExponent (w := w) (Finsupp.single i r + e) =
        MeanExp.ofExponent e + MeanExp.ofExponent (Finsupp.single i r) := by
      exact (add_comm (Finsupp.single i r) e)
    rw [hre] at h
    have hh := ih (ordinaryLeadingRelation_iterated_derivative i r h) rfl
    change H - v i * r ≤ jetWeight v e at hh
    change H ≤ jetWeight v (Finsupp.single i r + e)
    rw [jetWeight_add, jetWeight_single]
    linarith

theorem jetWeight_lattice {D : ℕ} (_hD : 0 < D) {u : Fin n → ℕ}
    (hu : ∀ i, v i = (u i : ℚ) / (D : ℚ)) (e : Fin n →₀ ℕ) :
    jetWeight v e = (Finsupp.weight u e : ℚ) / (D : ℚ) := by
  simp only [jetWeight, Finsupp.weight_eq_sum, hu, nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

theorem MeanVanishing.mono {J : Fin K → MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPowerSeries (Fin n) ℂ}
    {H G : ℚ} {p : MvPolynomial (Fin n) ℂ} (hp : MeanVanishing J v H p) (hGH : G ≤ H) :
    MeanVanishing J v G p := fun j i hi => hp j i (hi.trans_le hGH)

theorem MeanLeadingRelation.mono {J : Fin K → MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPowerSeries (Fin n) ℂ}
    {H G : ℚ} {d : MeanExp w} (hp : MeanLeadingRelation J v H d) (hGH : G ≤ H) :
    MeanLeadingRelation J v G d := by
  obtain ⟨p, hm, hv⟩ := hp
  exact ⟨p, hm, hv.mono hGH⟩

def meanOrderIndex (a : Fin n → ℂ) (K : ℕ) (v : Fin n → ℚ)
    (D : ℕ) (u : Fin n → ℕ) (d : MeanExp w) : ℕ := by
  classical
  exact Nat.findGreatest
    (fun k => MeanLeadingRelation (meanOrdinaryJet (K := K) a) v ((k : ℚ) / D) d)
    (Finsupp.weight u d.exponent)

theorem meanOrderIndex_attained {D : ℕ} {u : Fin n → ℕ}
    (hv : ∀ i, 0 ≤ v i) (d : MeanExp w) :
    MeanLeadingRelation (meanOrdinaryJet (K := K) a) v
      ((meanOrderIndex a K v D u d : ℚ) / D) d := by
  classical
  unfold meanOrderIndex
  apply Nat.findGreatest_spec
    (P := fun k : ℕ => MeanLeadingRelation (meanOrdinaryJet (K := K) a) v ((k : ℚ) / D) d)
    (m := 0) (Nat.zero_le _)
  exact meanLeadingRelation_of_nonpos (by simp) hv _

theorem meanOrderIndex_iff {D : ℕ} {u : Fin n → ℕ}
    (hD : 0 < D) (hu : ∀ i, v i = (u i : ℚ) / (D : ℚ))
    (hv : ∀ i, 0 ≤ v i) (hK : 0 < K) (hw : ∀ i, 0 < w i)
    (d : MeanExp w) (H : ℚ) :
    MeanLeadingRelation (meanOrdinaryJet (K := K) a) v H d ↔
      H ≤ (meanOrderIndex a K v D u d : ℚ) / D := by
  classical
  have hDQ : (0 : ℚ) < D := by exact_mod_cast hD
  refine ⟨fun h => ?_, fun h => (meanOrderIndex_attained hv d).mono h⟩
  let k := ⌈H * (D : ℚ)⌉₊
  have hceil : H ≤ (k : ℚ) / D := (le_div_iff₀ hDQ).mpr (Nat.le_ceil _)
  have hk : MeanLeadingRelation (meanOrdinaryJet (K := K) a) v ((k : ℚ) / D) d := by
    obtain ⟨p, hmon, hvan⟩ := h
    refine ⟨p, hmon, fun j i hi => hvan j i ?_⟩
    rw [jetWeight_lattice hD hu] at hi ⊢
    apply (div_lt_iff₀ hDQ).mpr
    have hiQ : (Finsupp.weight u i : ℚ) < k := (div_lt_div_iff_of_pos_right hDQ).mp hi
    have hiN : Finsupp.weight u i < k := by exact_mod_cast hiQ
    exact Nat.lt_ceil.mp hiN
  have hkle := ordinaryLeadingRelation_le_weight hK hw hk
  rw [jetWeight_lattice hD hu] at hkle
  have hkle' : (Finsupp.weight u d.exponent : ℕ) ≥ k := by
    exact_mod_cast (div_le_div_iff_of_pos_right hDQ).mp hkle
  have hmax : k ≤ meanOrderIndex a K v D u d := Nat.le_findGreatest hkle' hk
  exact hceil.trans (div_le_div_of_nonneg_right (by exact_mod_cast hmax) hDQ.le)

theorem meanOrderIndex_columns_iff {D : ℕ} {u : Fin n → ℕ}
    (hD : 0 < D) (hu : ∀ i, v i = (u i : ℚ) / (D : ℚ))
    (hv : ∀ i, 0 ≤ v i) (hK : 0 < K) (hw : ∀ i, 0 < w i)
    {H : ℚ} (b : MeanCutoffBasis (meanOrdinaryJet (K := K) a) v w H) (d : MeanExp w) :
    d ∈ b.columns ↔ (meanOrderIndex a K v D u d : ℚ) / D < H := by
  rw [b.mem_iff, meanOrderIndex_iff hD hu hv hK hw, not_le]

end

end PiClose
