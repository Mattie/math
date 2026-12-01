import OMAReductions.R_mo_83550_R1_H1_R1_H1_R1_H3_R1

namespace OMA.R_mo_83550_R1_H1_R1_H1_R1_H3_R1_H1_R1

-- A single weighted monomial chart works for arbitrarily large tensor powers.
open Real MvPowerSeries in
open MvPolynomial (homogeneousSubmodule) in
def H1 : Prop :=
  ∀ (θ A B C σ : ℚ) (η ε F : ℝ) (m : ℕ),
  let K := ⌊(C : ℝ)^m⌋₊
  let w := ((B : ℝ)^m)⁻¹
  let v := 2*K*(θ : ℝ)^m*w
  (0 < (θ : ℝ) ∧ (θ : ℝ) < A ∧ (A : ℝ) < B ∧ (B : ℝ) < 1 ∧
  1 < (C : ℝ) ∧ (B : ℝ) < 1/C ∧ (B : ℝ) < C*θ ∧ (C : ℝ)*θ < 1 ∧
  0 < η ∧ η < 1 ∧ 0 < ε ∧ ε ≤ 1/2 ∧
  ε < (5/2)*((A : ℝ)*(1-η)-θ)-(1-θ) ∧ 2/(θ : ℝ) < F ∧
  (5/2)/F < ε/3 ∧ 1 ≤ m ∧ ((log 4+4)*F*m+2*log 2)/v+100*K/w < ε/3 ∧
  2 < log 2/4*(η^2*(K : ℝ)*(θ : ℝ)^m/((m+1 : ℝ)*v*(A : ℝ)^m)) ∧
  0 < (σ : ℝ) ∧ (1+3*(σ : ℝ))^(m+1)*(1/2 : ℝ) < 1 ∧
  (1+3*(σ : ℝ))^m*(K*(θ : ℝ)^m) < 1 ∧ (1+(σ : ℝ))*θ < 1) →
  let S := (θ : ℝ)+log 4+log (2*K)+(5/2)+log (200*K)
  let X := max 1 (((log 4+4)*m+S)/(ε/3))
  let D := 2*(m+2 : ℝ)^(m+2)*(1+(m+2 : ℝ)/σ)^(m+2)*(max 1 (max v (1/θ)/min w 1))^(m+1)
  ∀ (p : ℕ → ℤ) (q : ℕ → ℕ),
  let wt := fun i : ℕ => (Nat.ceil (log (q i)) : ℝ)
  (∀ i < m, 2 ≤ q i ∧ p i ≠ 0 ∧ X < wt i ∧ D*((List.range i).reverse.map wt).prod < wt i) →
  (∀ i < m, |Real.pi-(p i : ℝ)/q i| ≤ (q i : ℝ)^(-(5/2 : ℝ))) →
  let J := Fin (m+1)
  ∃ (I : Type) (e : I → J →₀ ℕ) (r : ℚ) (V : J → ℚ), 0 < r ∧
  (∀ i, Finsupp.weight (Fin.cases w (fun j : Fin m => wt j)) (e i) ≤ (r : ℝ)) ∧
  (∀ i, (V i : ℝ) = Fin.cases v (fun j => wt j/θ) i) ∧
  ∀ L : ℝ, ∃ n : ℕ, L ≤ (n : ℝ)*r ∧
  let logSeries := (finSuccEquiv ℂ m).symm (PowerSeries.map MvPowerSeries.C (PowerSeries.log ℂ))
  Function.Surjective (fun (u : ℂ × homogeneousSubmodule I ℂ n) (j : Fin K)
    (a : {b : J →₀ ℕ // Finsupp.weight V b < (n : ℚ)*r}) =>
    coeff a.val (MvPolynomial.aeval (Fin.cases (1 + MvPowerSeries.X 0) (fun i =>
      MvPowerSeries.C (j.val*(2*Complex.I*(p i : ℂ)/q i)) + MvPowerSeries.X i.succ + logSeries))
      (MvPolynomial.C u.1 * MvPolynomial.aeval (fun i => MvPolynomial.monomial (e i) (1 : ℂ)) u.2.val)))

-- A change of affine frame contributes the scalar c. Every monomial in the
-- pullback of a homogeneous polynomial then has weight at most n times r.
open MvPolynomial in
def H2 : Prop :=
  ∀ (I : Type) (d : ℕ) (W : Fin d → ℝ) (r : ℚ) (e : I → Fin d →₀ ℕ),
    (∀ i, Finsupp.weight W (e i) ≤ (r : ℝ)) →
    ∀ (n : ℕ) (c : ℂ) (P : homogeneousSubmodule I ℂ n) a,
      a ∈ (C c * aeval (fun i => monomial (e i) (1 : ℂ)) P.val).support →
      Finsupp.weight W a ≤ (n : ℝ)*r

lemma degree_sum {d : ℕ} (W : Fin d → ℝ) (a : Fin d →₀ ℕ) (n : ℕ) (r : ℚ)
    (h : Finsupp.weight W a ≤ (n : ℝ)*r) :
    (∑ i, (a i : ℝ)*W i) ≤ (((n : ℚ)*r : ℚ) : ℝ) := by
  simpa only [Finsupp.weight_eq_sum, nsmul_eq_mul, Rat.cast_mul, Rat.cast_natCast] using h

set_option maxHeartbeats 650000 in
theorem main : H1 → H2 → OMA.R_mo_83550_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro geom bound θ A B C σ η ε F m K w v par S X D p q wt block approx L
  obtain ⟨I, e, r, V, _, he, hV, h⟩ := geom θ A B C σ η ε F m par p q block approx
  obtain ⟨n, hL, hn⟩ := h L
  refine ⟨(n : ℚ)*r, by simpa using hL, V, hV, ?_⟩
  intro polys indices logSeries y
  obtain ⟨⟨c, P⟩, hP⟩ := hn y
  let Q := MvPolynomial.C c *
    MvPolynomial.aeval (fun i => MvPolynomial.monomial (e i) (1 : ℂ)) P.val
  refine ⟨⟨Q, ?_⟩, hP⟩
  intro a ha
  let W : Fin (m+1) → ℝ := Fin.cases w (fun j : Fin m => wt j)
  exact degree_sum W a n r (bound I (m+1) W r e he n c P a ha)

end OMA.R_mo_83550_R1_H1_R1_H1_R1_H3_R1_H1_R1
