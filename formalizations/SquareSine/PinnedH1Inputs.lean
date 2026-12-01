import OMAReductions.R_mo_83550_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
import OAI.NumberTheory.PiExponent.Geometry.AdmissibleCurveInequality

/- The numerical data construction is adapted from JetQuotientBridge and ptc-prover-bot's
Cookson PR 119838, using OpenAI's PiExponent (Apache 2.0), revision 3344da59991ed94f9ba711217b29c1d760badfa6. -/
namespace MO83550.PinnedEndpoint
open OAI OAI.PiExponent

def ChartAt {m K : ℕ} {I : Type} (e : I → Fin (m+1) →₀ ℕ) (T : Fin m → ℕ)
    (E : Fin (m+1) → ℕ) (c : Fin K → Fin m → ℂ) (n : ℕ) : Prop :=
    let z := MvPolynomial.X (R := ℂ) (0 : Fin (m+1)) - 1
    let G (j : Fin K) : Fin (m+1) → MvPolynomial (Fin (m+1)) ℂ :=
      Fin.cases z (fun i => MvPolynomial.X i.succ - MvPolynomial.C (c j i) -
        Polynomial.aeval z (PowerSeries.trunc (T i) (PowerSeries.log ℂ)))
    let A := ∏ j : Fin K, Ideal.span (Set.range (fun i => G j i ^ E i))
    Function.Surjective (fun u : ℂ × MvPolynomial.homogeneousSubmodule I ℂ n =>
      Ideal.Quotient.mk (A^n) (MvPolynomial.C u.1 *
        MvPolynomial.aeval (fun i => MvPolynomial.monomial (e i) (1 : ℂ)) u.2.val))

/-- Uniform geometric input in terms of the already ported numerical data. -/
def FixedChart {nu : ℝ} (d : AdmissibleParameters nu Arithmetic.lcmConstant (Real.log 2 / 4)) : Prop :=
  ∃ (I : Type) (e : I → Fin (d.m+1) →₀ ℕ) (r : ℚ) (T : Fin d.m → ℕ) (E : Fin (d.m+1) → ℕ),
    0 < r ∧ (∀ i, Finsupp.weight (fun j => (d.curveDegreeWeights j : ℝ)) (e i) ≤ (r : ℝ)) ∧
    (∀ i, r ≤ (E i : ℚ)*d.curveJetWeights i) ∧
    (∀ i, d.curveJetWeights i.succ ≤ (T i : ℚ)*d.curveJetWeights 0) ∧
    ∀ᶠ n : ℕ in Filter.atTop, ChartAt e T E d.curveCenters n

private theorem list_prod_eq (f : ℕ → ℝ) (k : ℕ) :
    ((List.range k).reverse.map f).prod = ∏ j ∈ Finset.range k, f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.reverse_append, List.map_append, List.prod_append,
      Finset.prod_range_succ, ← ih]
    simp [mul_comm]

theorem h1_of_fixed_chart
    (geom : ∀ d : AdmissibleParameters (5/2) Arithmetic.lcmConstant (Real.log 2 / 4), FixedChart d) :
    OMA.R_mo_83550_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  let ν : ℝ := 5/2
  have hν : 2 < ν := by norm_num [ν]
  intro θ A B C σ η ε F m K w v hpar S X D p q wt hblock happ
  obtain ⟨hθ, hθA, hAB, hB1, hC1, hBC, hBCθ, hCθ, hη, hη1, hε, hε2, hgap, hF, hνF, hm, hdim,
    hcoll, hσ, hσvol, hσK, hσθ⟩ := hpar
  change ε < ν * ((A : ℝ) * (1-η) - θ) - (1-θ) at hgap
  change ν / F < ε / 3 at hνF
  have hνpos : 0 < ν := by linarith
  have hApos : (0 : ℝ) < A := by linarith
  have hBpos : (0 : ℝ) < B := by linarith
  have hm0 : 0 < m := hm
  have hK1 : 1 ≤ K := (Nat.one_le_floor_iff _).2 (one_le_pow₀ hC1.le)
  have hK1r : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hKpos : (0 : ℝ) < K := by linarith
  have hwpos : 0 < w := by
    show 0 < ((B : ℝ) ^ m)⁻¹
    positivity
  have hvpos : 0 < v := mul_pos (mul_pos (mul_pos two_pos hKpos) (pow_pos hθ m)) hwpos
  -- rational versions of w and v
  let w0q : ℚ := (B ^ m)⁻¹
  let v0q : ℚ := 2 * (K : ℚ) * θ ^ m * w0q
  have hw0c : ((w0q : ℚ) : ℝ) = w := by
    show (((B ^ m)⁻¹ : ℚ) : ℝ) = ((B : ℝ) ^ m)⁻¹
    rw [Rat.cast_inv, Rat.cast_pow]
  have hv0c : ((v0q : ℚ) : ℝ) = 2 * (K : ℝ) * (θ : ℝ) ^ m * w := by
    show ((2 * (K : ℚ) * θ ^ m * w0q : ℚ) : ℝ) = 2 * (K : ℝ) * (θ : ℝ) ^ m * w
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_pow, hw0c, Rat.cast_natCast,
      Rat.cast_ofNat]
  have hv0v : ((v0q : ℚ) : ℝ) = v := hv0c
  -- the parameters of OpenAI's construction
  have hgapA : 1 - (θ : ℝ) < ν * ((A : ℝ) - θ) := by
    have e : ν * ((A : ℝ) - θ) = ν * ((A : ℝ) * (1 - η) - θ) + ν * A * η := by ring
    have : 0 < ν * (A : ℝ) * η := mul_pos (mul_pos hνpos hApos) hη
    linarith
  let P : Parameters ν :=
    { theta := θ, A := A, B := B, C := C, eta := η, theta_pos := hθ, theta_lt_A := hθA,
      A_lt_B := hAB, B_lt_one := hB1, approximation_gap := hgapA, one_lt_C := hC1,
      B_lt_inv_C := hBC, B_lt_C_theta := hBCθ, C_theta_lt_one := hCθ, eta_pos := hη,
      eta_lt_one := hη1, gap_pos := by linarith }
  -- extend the m approximations to all indices by repeating the first one
  obtain ⟨p', hp'⟩ : ∃ p' : ℕ → ℤ, ∀ n, p' n = if n < m then p n else p 0 :=
    ⟨fun n => if n < m then p n else p 0, fun n => rfl⟩
  obtain ⟨q', hq'⟩ : ∃ q' : ℕ → ℕ, ∀ n, q' n = if n < m then q n else q 0 :=
    ⟨fun n => if n < m then q n else q 0, fun n => rfl⟩
  have hpq : ∀ n, 2 ≤ q' n ∧ p' n ≠ 0 ∧
      |Real.pi - (p' n : ℝ) / q' n| ≤ (q' n : ℝ) ^ (-ν) := by
    intro n
    by_cases hn : n < m
    · rw [hp', hq', if_pos hn, if_pos hn]
      exact ⟨(hblock n hn).1, (hblock n hn).2.1, happ n hn⟩
    · rw [hp', hq', if_neg hn, if_neg hn]
      exact ⟨(hblock 0 hm0).1, (hblock 0 hm0).2.1, happ 0 hm0⟩
  obtain ⟨x, hx0, hxs⟩ : ∃ x : ℕ → ℝ, x 0 = 1 ∧
      ∀ n, x (n + 1) = (Nat.ceil (Real.log (q' n)) : ℝ) :=
    ⟨fun n => if n = 0 then 1 else (Nat.ceil (Real.log (q' (n - 1))) : ℝ), by simp,
      fun n => by simp⟩
  have hx1 : ∀ i, 1 ≤ x i := by
    intro i
    cases i with
    | zero => simp [hx0]
    | succ n =>
      rw [hxs]
      have h2 : (1 : ℝ) < q' n := by exact_mod_cast (show 1 < q' n by have := (hpq n).1; omega)
      exact_mod_cast Nat.ceil_pos.mpr (Real.log_pos h2)
  have hxwt : ∀ i < m, x (i + 1) = wt i := by
    intro i hi
    show x (i + 1) = (Nat.ceil (Real.log (q i)) : ℝ)
    rw [hxs, hq', if_pos hi]
  -- the minimal weight
  haveI : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin m => x (i.val + 1)) Finset.univ_nonempty
  have hwX : ∀ i : Fin m, X < x (i.val + 1) := by
    intro i
    rw [hxwt i i.isLt]
    exact (hblock i i.isLt).2.2.1
  have hX1 : 1 ≤ X := le_max_left _ _
  have hwstarX : X < x (i0.val + 1) := hwX i0
  have hwstar_pos : 0 < x (i0.val + 1) := by linarith
  have hmargin : Arithmetic.lcmConstant * (∑ i : Fin m, 1 / x (i.val + 1)) +
      weightErrorCoefficient ν θ K / x (i0.val + 1) < ε / 3 := by
    have hXge : ((Real.log 4 + 4) * m + S) / (ε / 3) < x (i0.val + 1) :=
      lt_of_le_of_lt (le_max_right _ _) hwstarX
    have hnum : (Real.log 4 + 4) * m + S < x (i0.val + 1) * (ε / 3) :=
      (div_lt_iff₀ (by positivity)).mp hXge
    have hsum : ∑ i : Fin m, 1 / x (i.val + 1) ≤ m * (1 / x (i0.val + 1)) := by
      calc ∑ i : Fin m, 1 / x (i.val + 1) ≤ ∑ _i : Fin m, 1 / x (i0.val + 1) :=
            Finset.sum_le_sum (fun i _ =>
              one_div_le_one_div_of_le hwstar_pos (hi0 i (Finset.mem_univ _)))
        _ = m * (1 / x (i0.val + 1)) := by simp
    have hΛ : 0 ≤ Real.log 4 + 4 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
      linarith
    show (Real.log 4 + 4) * (∑ i : Fin m, 1 / x (i.val + 1)) + S / x (i0.val + 1) < ε / 3
    have h1 : (Real.log 4 + 4) * (∑ i : Fin m, 1 / x (i.val + 1)) ≤
        (Real.log 4 + 4) * (m * (1 / x (i0.val + 1))) := mul_le_mul_of_nonneg_left hsum hΛ
    have h2 : ((Real.log 4 + 4) * m + S) / x (i0.val + 1) < ε / 3 := by
      rw [div_lt_iff₀ hwstar_pos]
      linarith
    have h3 : (Real.log 4 + 4) * (m * (1 / x (i0.val + 1))) + S / x (i0.val + 1) =
        ((Real.log 4 + 4) * m + S) / x (i0.val + 1) := by ring
    linarith
  have hgrowth : PiExponentApprox.SeparatedWeightGrowth m
      (PiExponentApprox.weightSeparationFactor m (interpolationSeparationConstant m σ)
        (w0q : ℝ) (v0q : ℝ) (θ : ℝ)) x := by
    unfold PiExponentApprox.SeparatedWeightGrowth
    intro i hi him
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hk : k < m := by omega
    rw [Finset.prod_range_succ', hx0, mul_one]
    have hprod : ∏ j ∈ Finset.range k, x (j + 1) = ∏ j ∈ Finset.range k, wt j :=
      Finset.prod_congr rfl (fun j hj => hxwt j (by rw [Finset.mem_range] at hj; omega))
    rw [hprod, hxwt k hk, ← list_prod_eq]
    have hD : PiExponentApprox.weightSeparationFactor m (interpolationSeparationConstant m σ)
        (w0q : ℝ) (v0q : ℝ) (θ : ℝ) = D := by
      rw [hw0c, hv0v]
      try rfl
    rw [hD]
    exact (hblock k hk).2.2.2
  have hvol : (K : ℝ) * ((w0q : ℝ) / (v0q : ℝ)) * (θ : ℝ) ^ m = 1 / 2 := by
    rw [hv0c, hw0c]
    have hne : (K : ℝ) * (θ : ℝ) ^ m * w ≠ 0 :=
      ne_of_gt (mul_pos (mul_pos hKpos (pow_pos hθ m)) hwpos)
    have e : (K : ℝ) * (w / (2 * (K : ℝ) * (θ : ℝ) ^ m * w)) * (θ : ℝ) ^ m =
        ((K : ℝ) * (θ : ℝ) ^ m * w) / (2 * ((K : ℝ) * (θ : ℝ) ^ m * w)) := by ring
    rw [e, div_eq_iff (mul_ne_zero two_ne_zero hne)]
    ring
  have hvol1 : (K : ℝ) * (θ : ℝ) ^ m < 1 := by
    have h1 : 1 ≤ (1 + 3 * (σ : ℝ)) ^ m := one_le_pow₀ (by linarith)
    have h2 : 0 ≤ (K : ℝ) * (θ : ℝ) ^ m := by positivity
    nlinarith
  let d : AdmissibleParameters ν Arithmetic.lcmConstant (Real.log 2 / 4) :=
    { base := P
      epsilon := ε
      F0 := F
      m := m
      K := K
      w0 := w0q
      v0 := v0q
      sigma := σ
      p := p'
      q := q'
      x := x
      wstar := x (i0.val + 1)
      epsilon_pos := hε
      epsilon_lt_gap := hgap
      epsilon_le_half := hε2
      F0_pos := by
        have : 0 < 2 / (θ : ℝ) := by positivity
        linarith
      F0_large := hF
      initial_margin := hνF
      m_pos := hm
      K_eq := rfl
      K_pos := hK1
      w0_eq := hw0c.trans rfl
      v0_eq := hv0c.trans rfl
      w0_pos := by rw [hw0c]; exact hwpos
      v0_pos := by rw [hv0v]; exact hvpos
      volume_eq := hvol
      volume_lt_one := hvol1
      dimension_margin := by rw [hv0v, hw0c]; exact hdim
      collision_margin := by rw [hv0v]; exact hcoll
      sigma_pos := hσ
      sigma_volume := by
        have h := hσvol
        rw [← hvol] at h
        exact h
      sigma_centers := hσK
      sigma_theta := hσθ
      x_zero := hx0
      x_log := hxs
      approximations := hpq
      x_one_le := hx1
      weight_growth := hgrowth
      wstar_pos := hwstar_pos
      wstar_lower := fun i => hi0 i (Finset.mem_univ _)
      wstar_attained := ⟨i0, rfl⟩
      weight_margin := hmargin }
  have hc : d.curveCenters = fun (j : Fin K) (i : Fin m) =>
      (j.val : ℂ) * (2 * Complex.I * (p i.val : ℂ) / (q i.val : ℂ)) := by
    funext j i
    change (j.val : ℂ) * (2 * Complex.I * (p' i.val : ℂ) / (q' i.val : ℂ)) = _
    rw [hp', hq', if_pos i.isLt, if_pos i.isLt]
  have hw (i : Fin (m+1)) : (d.curveDegreeWeights i : ℝ) = Fin.cases w (fun j : Fin m => wt j) i := by
    cases i using Fin.cases with
    | zero => exact hw0c
    | succ j => exact (d.cast_rationalWeight (j.val+1)).trans (hxwt j j.isLt)
  have hv (i : Fin (m+1)) : (d.curveJetWeights i : ℝ) =
      Fin.cases v (fun j : Fin m => wt j / θ) i := by
    cases i using Fin.cases with
    | zero => exact hv0v
    | succ j =>
      change ((d.rationalWeight (j.val+1) / θ : ℚ) : ℝ) = wt j / θ
      rw [Rat.cast_div, d.cast_rationalWeight]
      exact congrArg (fun u : ℝ => u / θ) (hxwt j j.isLt)
  obtain ⟨I,e,r,T,E,hr,he,hE,hT,hgeom⟩ := geom d
  refine ⟨I,e,r,d.curveJetWeights,T,E,hr,?_,hv,?_,hE,hT,?_⟩
  · intro j
    have heq : (fun k => (d.curveDegreeWeights k : ℝ)) = Fin.cases w (fun k : Fin m => wt k) := funext hw
    have hb := he j
    rw [heq] at hb
    exact hb
  · rw [← hc]
    intro j k h
    exact d.curveCenters_injective ⟨0,hm⟩ (congrFun h ⟨0,hm⟩)
  · intro z G A L
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hgeom
    let n := max N ⌈L / (r : ℝ)⌉₊
    have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
    refine ⟨n,(div_le_iff₀ hr').mp ((Nat.le_ceil _).trans
      (by exact_mod_cast (le_max_right N ⌈L / (r : ℝ)⌉₊))),?_⟩
    have hh := hN n (le_max_left _ _)
    exact (congrArg (fun centers => ChartAt e T E centers n) hc).mp hh

end MO83550.PinnedEndpoint

#print axioms MO83550.PinnedEndpoint.h1_of_fixed_chart
