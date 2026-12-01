import OMAReductions.R_mo_83550_R1_H1_R1_H1_R1_H3_R1_H1_R1

namespace OMA.R_mo_83550_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1

-- Surjectivity to the quotient by the power of the product of the affine center ideals.
open Real MvPolynomial in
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
  let c := fun (j : Fin K) (i : Fin m) => (j.val : ℂ)*(2*Complex.I*(p i : ℂ)/q i)
  ∃ (I : Type) (e : I → J →₀ ℕ) (r : ℚ) (V : J → ℚ) (T : Fin m → ℕ) (E : J → ℕ),
  0 < r ∧ (∀ i, Finsupp.weight (Fin.cases w (fun j : Fin m => wt j)) (e i) ≤ (r : ℝ)) ∧
  (∀ i, (V i : ℝ) = Fin.cases v (fun j => wt j/θ) i) ∧ Function.Injective c ∧
  (∀ i, r ≤ (E i : ℚ)*V i) ∧ (∀ i, V i.succ ≤ (T i : ℚ)*V 0) ∧
  let z : MvPolynomial J ℂ := MvPolynomial.X (R := ℂ) (0 : J) - 1
  let G (j : Fin K) : J → MvPolynomial J ℂ := Fin.cases z (fun i =>
    MvPolynomial.X i.succ-MvPolynomial.C (c j i)-Polynomial.aeval z (PowerSeries.trunc (T i) (PowerSeries.log ℂ)))
  let A := ∏ j : Fin K, Ideal.span (Set.range (fun i => G j i ^ E i))
  ∀ L : ℝ, ∃ n : ℕ, L ≤ (n : ℝ)*r ∧
  Function.Surjective (fun u : ℂ × homogeneousSubmodule I ℂ n => Ideal.Quotient.mk (A^n)
    (MvPolynomial.C (σ := J) u.1 * aeval (fun i => monomial (e i) (1 : ℂ)) u.2.val))

-- Ordinary polynomials can interpolate arbitrary simultaneous packets at distinct centers.
open MvPowerSeries in
def H2 : Prop :=
  ∀ (m K : ℕ) (c : Fin K → Fin m → ℂ) (V : Fin (m+1) → ℚ) (H : ℚ),
    Function.Injective c → (∀ i, 0 < V i) →
    let logSeries := (finSuccEquiv ℂ m).symm (PowerSeries.map MvPowerSeries.C (PowerSeries.log ℂ))
    Function.Surjective (fun (P : MvPolynomial (Fin (m+1)) ℂ) (j : Fin K)
      (a : {b : Fin (m+1) →₀ ℕ // Finsupp.weight V b < H}) =>
      coeff a.val (MvPolynomial.aeval (Fin.cases (1 + MvPowerSeries.X 0) (fun i =>
        MvPowerSeries.C (c j i) + MvPowerSeries.X i.succ + logSeries)) P))

-- Congruence modulo the powered product ideal preserves every coefficient below the cutoff.
open MvPolynomial in
def H3 : Prop :=
  ∀ (m K : ℕ) (c : Fin K → Fin m → ℂ) (T : Fin m → ℕ) (E : Fin (m+1) → ℕ)
    (V : Fin (m+1) → ℚ) (r : ℚ) (n : ℕ),
    (∀ i, 0 ≤ V i) → (∀ i, V i.succ ≤ (T i : ℚ)*V 0) → (∀ i, r ≤ (E i : ℚ)*V i) →
    let J := Fin (m+1)
    let z : MvPolynomial J ℂ := MvPolynomial.X (R := ℂ) (0 : J) - 1
    let G (j : Fin K) : J → MvPolynomial J ℂ := Fin.cases z (fun i =>
      X i.succ-C (c j i)-Polynomial.aeval z (PowerSeries.trunc (T i) (PowerSeries.log ℂ)))
    let A := ∏ j : Fin K, Ideal.span (Set.range (fun i => G j i ^ E i))
    let logSeries := (MvPowerSeries.finSuccEquiv ℂ m).symm (PowerSeries.map MvPowerSeries.C (PowerSeries.log ℂ))
    let jet (j : Fin K) := MvPolynomial.aeval (R := ℂ) (Fin.cases (1+MvPowerSeries.X 0) (fun i =>
      MvPowerSeries.C (c j i) + MvPowerSeries.X i.succ + logSeries))
    ∀ P Q : MvPolynomial J ℂ, P-Q ∈ A^n →
      ∀ (j : Fin K) (a : {b : J →₀ ℕ // Finsupp.weight V b < (n : ℚ)*r}),
        MvPowerSeries.coeff a.val (jet j P) = MvPowerSeries.coeff a.val (jet j Q)
theorem main : H1 → H2 → H3 → OMA.R_mo_83550_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro geometry interpolate congruence θ A B C σ η ε F m K w v par S X D p q wt block approx J
  let c := fun (j : Fin K) (i : Fin m) => (j.val : ℂ)*(2*Complex.I*(p i : ℂ)/q i)
  obtain ⟨I, e, r, V, T, E, hr, he, hV, hc, hE, hT, h⟩ :=
    geometry θ A B C σ η ε F m par p q block approx
  have hv (i) : 0 < V i := by
    by_contra! hi
    exact (not_le_of_gt hr) ((hE i).trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hi))
  refine ⟨I, e, r, V, hr, he, hV, ?_⟩
  intro L
  obtain ⟨n, hL, hs⟩ := h L
  refine ⟨n, hL, ?_⟩
  intro logSeries y
  obtain ⟨P,hP⟩ := interpolate m K c V ((n : ℚ)*r) hc hv y
  obtain ⟨u, hu⟩ := hs (Ideal.Quotient.mk _ P)
  refine ⟨u, ?_⟩
  funext j a
  exact (congruence m K c T E V r n (fun i => (hv i).le) hT hE _ P
    (Ideal.Quotient.eq.mp hu) j a).trans (congrFun (congrFun hP j) a)

end OMA.R_mo_83550_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
