import OMAReductions.R_mo_83550_R1_H1_R1_H1_R1

namespace OMA.R_mo_83550_R1_H1_R1_H1_R1_H3_R1

-- Weighted polynomial interpolation for the complete formal logarithm.
open MvPowerSeries Real in
def H1 : Prop :=
  ∀ (θ A B C σ : ℚ) (η ε F : ℝ) (m : ℕ),
    let K := ⌊(C : ℝ) ^ m⌋₊
    let w := ((B : ℝ) ^ m)⁻¹
    let v := 2 * K * (θ : ℝ) ^ m * w
    (0 < (θ : ℝ) ∧ (θ : ℝ) < A ∧ (A : ℝ) < B ∧ (B : ℝ) < 1 ∧
    1 < (C : ℝ) ∧ (B : ℝ) < 1 / C ∧ (B : ℝ) < C * θ ∧ (C : ℝ) * θ < 1 ∧
    0 < η ∧ η < 1 ∧ 0 < ε ∧ ε ≤ 1/2 ∧
    ε < (5/2) * ((A : ℝ) * (1-η) - θ) - (1 - θ) ∧ 2 / (θ : ℝ) < F ∧
    (5/2) / F < ε / 3 ∧ 1 ≤ m ∧
    ((log 4 + 4) * F * m + 2 * log 2) / v + 100 * K / w < ε / 3 ∧
    2 < log 2 / 4 * (η^2 * (K : ℝ) * (θ : ℝ)^m / ((m+1 : ℝ) * v * (A : ℝ)^m)) ∧
    0 < (σ : ℝ) ∧ (1 + 3 * (σ : ℝ))^(m+1) * (1/2 : ℝ) < 1 ∧
    (1 + 3 * (σ : ℝ))^m * (K * (θ : ℝ)^m) < 1 ∧ (1 + (σ : ℝ)) * θ < 1) →
    let S : ℝ := (θ : ℝ) + log 4 + log (2*K) + (5/2) + log (200*K)
    let X := max 1 (((log 4 + 4) * m + S) / (ε/3))
    let D := 2 * (m+2 : ℝ)^(m+2) * (1 + (m+2 : ℝ) / σ)^(m+2) *
      (max 1 (max v (1 / θ) / min w 1))^(m+1)
    ∀ (p : ℕ → ℤ) (q : ℕ → ℕ),
      let wt := fun i : ℕ => (Nat.ceil (log (q i)) : ℝ)
      (∀ i < m, 2 ≤ q i ∧ p i ≠ 0 ∧ X < wt i ∧
        D * ((List.range i).reverse.map wt).prod < wt i) →
      (∀ i < m, |Real.pi - (p i : ℝ) / q i| ≤ (q i : ℝ) ^ (-(5/2 : ℝ))) →
      ∀ L : ℝ, ∃ H : ℚ, L ≤ (H : ℝ) ∧ ∃ V : Fin (m+1) → ℚ,
      (∀ i, (V i : ℝ) = Fin.cases v (fun j => wt j / θ) i) ∧
      (let polys := {P : MvPolynomial (Fin (m+1)) ℂ // ∀ a ∈ P.support,
        (∑ i : Fin (m+1), (a i : ℝ) * Fin.cases w (fun j => wt j) i) ≤ (H : ℝ)}
      let indices := {a : Fin (m+1) →₀ ℕ // Finsupp.weight V a < H}
      let logSeries : MvPowerSeries (Fin (m+1)) ℂ :=
        (finSuccEquiv ℂ m).symm (PowerSeries.map MvPowerSeries.C (PowerSeries.log ℂ))
      Function.Surjective (fun (P : polys) (j : Fin K) (a : indices) =>
        coeff a.val (MvPolynomial.aeval
          (Fin.cases (1 + MvPowerSeries.X 0) (fun i =>
            MvPowerSeries.C (j.val * (2*Complex.I*(p i : ℂ)/q i)) + MvPowerSeries.X i.succ + logSeries)) P.val)))

-- Replacing the logarithm by the prescribed truncations preserves attainable
-- packets and yields independent rows in the finite coefficient matrix.
def H2 : Prop :=
  ∀ (m K : ℕ) (w v θ : ℝ) (weights : Fin m → ℝ) (center : Fin m → ℂ)
    (orders : Fin m → ℕ) (H : ℚ) (V : Fin (m+1) → ℚ),
    0 < w → 0 < v → 0 < θ → (∀ i, 0 < weights i) →
    (∀ i, 0 < V i) → (∀ i, (V i : ℝ) = Fin.cases v (fun j => weights j / θ) i) →
    (∀ i : Fin m, V i.succ ≤ (orders i : ℚ) * V 0) →
    (let polys := {P : MvPolynomial (Fin (m+1)) ℂ // ∀ a ∈ P.support,
        (∑ i : Fin (m+1), (a i : ℝ) * Fin.cases w (fun j => weights j) i) ≤ (H : ℝ)}
      let indices := {a : Fin (m+1) →₀ ℕ // Finsupp.weight V a < H}
      let logSeries : MvPowerSeries (Fin (m+1)) ℂ :=
        (MvPowerSeries.finSuccEquiv ℂ m).symm (PowerSeries.map MvPowerSeries.C (PowerSeries.log ℂ))
      Function.Surjective (fun (P : polys) (j : Fin K) (a : indices) =>
        MvPowerSeries.coeff a.val (MvPolynomial.aeval
          (Fin.cases (1 + MvPowerSeries.X (0 : Fin (m+1))) (fun i =>
            MvPowerSeries.C ((j.val : ℂ) * (center i)) + MvPowerSeries.X i.succ + logSeries)) P.val))) →
      let R := {b : Fin (m+1) → ℕ // v*b 0 + (∑ i : Fin m, weights i*b i.succ)/θ < (H : ℝ)}
      let T := {a : Fin (m+1) → ℕ // w*a 0 + ∑ i : Fin m, weights i*a i.succ ≤ (H : ℝ)}
      LinearIndependent ℂ (fun r : Fin K × R => fun t : T =>
        let b := r.2.val
        let a := t.val
        ((MvPolynomial.C (σ := Fin m) ((1+(Polynomial.X : Polynomial ℂ))^a 0) * ∏ i : Fin m,
          (MvPolynomial.C (σ := Fin m) (Polynomial.C ((r.1.val : ℂ)*(center i)) +
            PowerSeries.trunc (orders i) (PowerSeries.log ℂ)) +
            MvPolynomial.X (R := Polynomial ℂ) i)^a i.succ).coeff
              (Finsupp.equivFunOnFinite.symm (fun i : Fin m => b i.succ))).coeff (b 0))

theorem main : H1 → H2 → OMA.R_mo_83550_R1_H1_R1_H1_R1.H3 := by
  intro packets convertPackets θ A B C σ η ε F m K w v par S X D p q wt block approx L
  obtain ⟨H, hL, V, hrow, hpacket⟩ :=
    packets θ A B C σ η ε F m par p q block approx L
  have hθ : 0 < (θ : ℝ) := par.1
  have hB : 0 < (B : ℝ) := hθ.trans (par.2.1.trans par.2.2.1)
  have hw : 0 < w := by dsimp [w]; positivity
  have hK : 1 ≤ K := (Nat.one_le_floor_iff _).2 (one_le_pow₀ par.2.2.2.2.1.le)
  have hv : 0 < v := by dsimp [v]; positivity
  have hwt (i : Fin m) : 0 < wt i := lt_trans (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (block i i.isLt).2.2.1
  have hV (i) : 0 < V i := by
    have hp : 0 < (V i : ℝ) := by
      rw [hrow]
      exact Fin.cases hv (fun j => div_pos (hwt j) hθ) i
    exact_mod_cast hp
  have horder (i : Fin m) : V i.succ ≤ (⌈F * wt i / v⌉₊ : ℚ) * V 0 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hF, _⟩ := par
    have hF' : 1 / (θ : ℝ) ≤ F := (div_le_div_of_nonneg_right (by norm_num) hθ.le).trans hF.le
    have haux : wt i / (θ : ℝ) ≤ (⌈F * wt i / v⌉₊ : ℝ) * v := by
      calc
        _ = (1 / (θ : ℝ)) * wt i := by ring
        _ ≤ F * wt i := mul_le_mul_of_nonneg_right hF' (hwt i).le
        _ ≤ _ := (div_le_iff₀ hv).mp (Nat.le_ceil _)
    have hh : (V i.succ : ℝ) ≤ (⌈F * wt i / v⌉₊ : ℝ) * (V 0 : ℝ) := by
      simpa only [hrow, Fin.cases_zero, Fin.cases_succ] using haux
    exact_mod_cast hh
  exact ⟨H, hL, convertPackets m K w v θ (fun i => wt i)
    (fun i => 2 * Complex.I * (p i : ℂ) / q i) (fun i => ⌈F * wt i / v⌉₊)
    H V hw hv hθ hwt hV hrow horder hpacket⟩

end OMA.R_mo_83550_R1_H1_R1_H1_R1_H3_R1
