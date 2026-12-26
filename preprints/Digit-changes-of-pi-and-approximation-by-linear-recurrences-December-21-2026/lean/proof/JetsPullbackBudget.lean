import JetsCurveZero
import JetsSeparatedSeries
import OAI.NumberTheory.PiExponent.Polynomials.AuxiliaryPolynomial

namespace PiClose

open scoped BigOperators
open MvPowerSeries
open OAI OAI.PiExponent CurveValuationCenter PolynomialPoleBound

noncomputable section

variable {E : Type*} [Field E] [Algebra ℂ E] [Algebra.EssFiniteType ℂ E]
variable {ι : Type} [Fintype ι]

local notation "Place" => NormalizedPlace ℂ E
local notation "Divisor" => Place →₀ ℚ

def poleBound (D : Divisor) (b : ℚ) (x : E) : Prop :=
  ∀ p : Place, ((-(b : ℝ) * (D p : ℝ) : ℝ) : WithTop ℝ) ≤ realValuation p.valuation x

omit [Algebra.EssFiniteType ℂ E] in
theorem poleBound_one (D : Divisor) : poleBound D 0 (1 : E) := by
  intro p
  simp

omit [Algebra.EssFiniteType ℂ E] in
theorem poleBound_mul {D : Divisor} {b c : ℚ} {x y : E}
    (hx : poleBound D b x) (hy : poleBound D c y) : poleBound D (b+c) (x*y) := by
  intro p
  rw [(realValuation p.valuation).map_mul]
  have hq : -((b + c : ℚ) : ℝ) * (D p : ℝ) =
      -(b : ℝ) * (D p : ℝ) + -(c : ℝ) * (D p : ℝ) := by push_cast; ring
  rw [hq, WithTop.coe_add]
  exact add_le_add (hx p) (hy p)

abbrev TupleSeries (A : Finset Place) (ι : Type) := (ι → A) → MvPowerSeries ι ℂ

def factorSeries (A : Finset Place) (h : Algebra.trdeg ℂ E ≤ 1)
    (p : ι → A) (i : ι) (x : markedRegularRing A) : MvPowerSeries ι ℂ :=
  (markedExpansion A h (p i) x).toMvPowerSeries i

def HasSeparatedBudget (A : Finset Place) (h : Algebra.trdeg ℂ E ≤ 1)
    (D : Divisor) (N : ℚ) (F : TupleSeries A ι) : Prop :=
  ∃ (I : Type) (hI : Fintype I), letI := hI
    ∃ (a : I → ℂ) (b : I → ι → ℚ) (f : I → ι → markedRegularRing A),
      (∀ i k, 0 ≤ b i k) ∧ (∀ i, ∑ k, b i k ≤ N) ∧
      (∀ i k, poleBound D (b i k) (f i k : E)) ∧
      ∀ p, F p = ∑ i, C (a i) * ∏ k, factorSeries A h p k (f i k)

namespace HasSeparatedBudget

variable {A : Finset (NormalizedPlace ℂ E)} {h : Algebra.trdeg ℂ E ≤ 1}
variable {D : (NormalizedPlace ℂ E) →₀ ℚ}
variable {N M : ℚ} {F G : TupleSeries (E := E) A ι}

theorem mono (hF : HasSeparatedBudget A h D N F) (hNM : N ≤ M) :
    HasSeparatedBudget A h D M F := by
  obtain ⟨I, hi, a, b, f, hb, hsum, hp, he⟩ := hF
  exact ⟨I, hi, a, b, f, hb, fun i => (hsum i).trans hNM, hp, he⟩

theorem const {A : Finset (NormalizedPlace ℂ E)} {h : Algebra.trdeg ℂ E ≤ 1}
    {D : (NormalizedPlace ℂ E) →₀ ℚ} (N : ℚ) (hN : 0 ≤ N) (a : ℂ) :
    HasSeparatedBudget (E := E) (ι := ι) A h D N (fun _ => C a) := by
  refine ⟨PUnit, inferInstance, fun _ => a, fun _ _ => 0, fun _ _ => 1, ?_, ?_, ?_, ?_⟩
  · simp
  · simpa using hN
  · intro i k
    exact poleBound_one D
  · intro p
    simp [factorSeries]

theorem add (hF : HasSeparatedBudget A h D N F) (hG : HasSeparatedBudget A h D N G) :
    HasSeparatedBudget A h D N (F + G) := by
  classical
  obtain ⟨I, hI, a, b, f, hb, hs, hf, hF⟩ := hF
  obtain ⟨J, hJ, a', b', f', hb', hs', hf', hG⟩ := hG
  refine ⟨I ⊕ J, inferInstance, Sum.elim a a', Sum.elim b b', Sum.elim f f', ?_, ?_, ?_, ?_⟩
  · intro i k; cases i with | inl i => exact hb i k | inr i => exact hb' i k
  · intro i; cases i with | inl i => exact hs i | inr i => exact hs' i
  · intro i k; cases i with | inl i => exact hf i k | inr i => exact hf' i k
  · intro p
    simp only [Pi.add_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hF p, hG p]

theorem mul (hF : HasSeparatedBudget A h D N F) (hG : HasSeparatedBudget A h D M G) :
    HasSeparatedBudget A h D (N+M) (F*G) := by
  classical
  obtain ⟨I, hI, a, b, f, hb, hs, hf, hF⟩ := hF
  obtain ⟨J, hJ, a', b', f', hb', hs', hf', hG⟩ := hG
  refine ⟨I × J, inferInstance, fun ij => a ij.1 * a' ij.2,
    fun ij k => b ij.1 k + b' ij.2 k, fun ij k => f ij.1 k * f' ij.2 k, ?_, ?_, ?_, ?_⟩
  · exact fun ij k => add_nonneg (hb ij.1 k) (hb' ij.2 k)
  · intro ij
    rw [Finset.sum_add_distrib]
    exact add_le_add (hs ij.1) (hs' ij.2)
  · exact fun ij k => poleBound_mul (hf ij.1 k) (hf' ij.2 k)
  · intro p
    simp only [Pi.mul_apply, hF p, hG p, Finset.sum_mul_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [factorSeries, map_mul, Finset.prod_mul_distrib]
    ring

theorem prod {J : Type*} (s : Finset J) (w : J → ℚ) (H : J → TupleSeries A ι)
    (hH : ∀ j ∈ s, HasSeparatedBudget A h D (w j) (H j)) :
    HasSeparatedBudget A h D (∑ j ∈ s, w j) (∏ j ∈ s, H j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    convert const (A := A) (h := h) (D := D) (ι := ι) 0 le_rfl 1 using 1
    ext p d
    simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact (hH j (Finset.mem_insert_self _ _)).mul (ih fun k hk => hH k (Finset.mem_insert_of_mem hk))

theorem pow (hF : HasSeparatedBudget A h D N F) (n : ℕ) :
    HasSeparatedBudget A h D (n * N) (F^n) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero]
    convert const (A := A) (h := h) (D := D) (ι := ι) 0 le_rfl 1 using 1
    ext p d
    simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact ih.mul hF

theorem atom_add (x : markedRegularRing A) (w : ℚ) (hw : 0 ≤ w)
    (hx : poleBound D w (x : E)) :
    HasSeparatedBudget A h D w (fun p : ι → A => ∑ i, factorSeries A h p i x) := by
  classical
  refine ⟨ι, inferInstance, fun _ => 1,
    fun i k => if k = i then w else 0, fun i k => if k = i then x else 1,
    ?_, ?_, ?_, ?_⟩
  · intro i k
    by_cases he : k = i <;> simp [he, hw]
  · intro i
    simp
  · intro i k
    by_cases he : k = i <;> simp only [he, ite_true, ite_false]
    · exact hx
    · exact poleBound_one D
  · intro p
    apply Finset.sum_congr rfl
    intro i _
    rw [map_one, one_mul, Finset.prod_eq_single i]
    · simp
    · intro k _ hk
      simp [factorSeries, hk]
    · simp

theorem atom_mul (x : markedRegularRing A) (w : ℚ) (hw : 0 ≤ w)
    (hx : poleBound D w (x : E)) :
    HasSeparatedBudget A h D ((Fintype.card ι : ℚ) * w)
      (fun p : ι → A => ∏ i, factorSeries A h p i x) := by
  refine ⟨PUnit, inferInstance, fun _ => 1, fun _ _ => w, fun _ _ => x,
    fun _ _ => hw, ?_, fun _ _ => hx, ?_⟩
  · intro i
    simp
  · intro p
    simp

end HasSeparatedBudget

/-- Pulling a weighted-degree polynomial back along coordinates with
separated pole expansions gives a separated expansion of the same budget. -/
theorem aeval_separated_budget {σ : Type*}
    (A : Finset Place) (h : Algebra.trdeg ℂ E ≤ 1) (D : Divisor)
    (w : σ → ℚ) (N : ℚ) (hN : 0 ≤ N)
    (P : MvPolynomial σ ℂ)
    (hP : ∀ d ∈ P.support, Finsupp.weight w d ≤ N)
    (z : σ → TupleSeries A ι)
    (hz : ∀ i, HasSeparatedBudget A h D (w i) (z i)) :
    HasSeparatedBudget A h D N (MvPolynomial.aeval z P) := by
  classical
  have hsum : (∑ d ∈ P.support, MvPolynomial.aeval z (MvPolynomial.monomial d (P.coeff d))) =
      MvPolynomial.aeval z P := by
    rw [← map_sum, MvPolynomial.support_sum_monomial_coeff]
  rw [← hsum]
  have hmon (d : σ →₀ ℕ) (hd : d ∈ P.support) :
      HasSeparatedBudget A h D N (MvPolynomial.aeval z (MvPolynomial.monomial d (P.coeff d))) := by
    rw [MvPolynomial.aeval_monomial, Finsupp.prod]
    have hp := HasSeparatedBudget.prod d.support (fun i => d i * w i) (fun i => z i ^ d i)
      (fun i _ => (hz i).pow (d i))
    have hc := HasSeparatedBudget.const (A := A) (h := h) (D := D) (ι := ι) 0 le_rfl (P.coeff d)
    have he : (algebraMap ℂ (TupleSeries A ι)) (P.coeff d) = fun _ => C (P.coeff d) := rfl
    rw [he]
    apply (hc.mul hp).mono
    simpa [Finsupp.weight_apply, Finsupp.sum, mul_comm] using hP d hd
  let H (d : σ →₀ ℕ) := MvPolynomial.aeval z (MvPolynomial.monomial d (P.coeff d))
  change HasSeparatedBudget A h D N (∑ d ∈ P.support, H d)
  generalize P.support = s at hmon ⊢
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    convert HasSeparatedBudget.const (A := A) (h := h) (D := D) (ι := ι) N hN 0 using 1
    ext p d
    simp
  | insert d s hd ih =>
    rw [Finset.sum_insert hd]
    exact (hmon d (Finset.mem_insert_self _ _)).add (ih fun e he => hmon e (Finset.mem_insert_of_mem he))

private theorem coeff_of_separated {A : Finset Place} {h : Algebra.trdeg ℂ E ≤ 1}
    {I : Type*} [Fintype I] (a : I → ℂ) (f : I → ι → markedRegularRing A)
    (p : ι → A) (α : ι →₀ ℕ) :
    coeff α (∑ i, C (a i) * ∏ k, factorSeries A h p k (f i k)) =
      ∑ i, a i * ∏ k, markedTaylor A h (f i k) (p k, α k) := by
  classical
  simp only [map_sum, coeff_C_mul, factorSeries, coeff_separated_prod]
  rfl

/-- Read a low-weight Taylor coefficient from a nonzero pullback of budget N. -/
theorem HasSeparatedBudget.exists_low_coeff
    {A : Finset Place} (hA : A.Nonempty) (h : Algebra.trdeg ℂ E = 1)
    {D : Divisor} (hD : ∀ p, 0 ≤ D p)
    (μ : A → ℚ) (hμ : ∀ p, 0 < μ p) {N : ℚ} (hN : 0 ≤ N)
    {F : TupleSeries (E := E) A ι} (hf : HasSeparatedBudget A h.le D N F)
    (hne : ∃ p, F p ≠ 0) :
    ∃ p α, coeff α (F p) ≠ 0 ∧
      Finsupp.weight (fun k => (μ (p k))⁻¹) α ≤
        N * (D.sum (fun _ q => q) / ∑ p, μ p) := by
  classical
  obtain ⟨I, hI, a, b, f, hb0, hb, hfp, heq⟩ := hf
  let n := Fintype.card ι
  let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
  have hcoeff (t : Fin n → A × ℕ) :
      separatedCoeff a (fun i k => markedTaylor A h.le (f i (e k))) t =
        coeff (Finsupp.equivFunOnFinite.symm (fun k => (t (e.symm k)).2))
          (F (fun k => (t (e.symm k)).1)) := by
    rw [heq, coeff_of_separated, separatedCoeff]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    calc
      _ = ∏ k, markedTaylor A h.le (f i k) (t (e.symm k)) := by
        simpa only [Equiv.symm_apply_apply] using
          (Equiv.prod_comp e (fun k => markedTaylor A h.le (f i k) (t (e.symm k))))
      _ = _ := by
        apply Finset.prod_congr rfl
        intro k _
        change markedTaylor A h.le (f i k) (t (e.symm k)) =
          markedTaylor A h.le (f i k) ((t (e.symm k)).1, (t (e.symm k)).2)
        rw [Prod.mk.eta]
  have hne' : ∃ t, separatedCoeff a (fun i k => markedTaylor A h.le (f i (e k))) t ≠ 0 := by
    obtain ⟨p, hp⟩ := hne
    obtain ⟨α, hα⟩ : ∃ α, coeff α (F p) ≠ 0 := by
      by_contra hn
      push Not at hn
      apply hp
      ext α
      rw [hn, map_zero]
    refine ⟨fun k => (p (e k), α (e k)), ?_⟩
    rw [hcoeff]
    simpa using hα
  obtain ⟨t, ht, hcost⟩ := curve_product_zero_rat A hA h D hD μ hμ n N hN a
    (fun i k => b i (e k)) (fun i k => hb0 i (e k)) (fun i k => f i (e k))
    (fun i => (Equiv.sum_comp e (b i)).trans_le (hb i))
    (fun i k => hfp i (e k)) hne'
  rw [hcoeff] at ht
  refine ⟨fun k => (t (e.symm k)).1,
    Finsupp.equivFunOnFinite.symm (fun k => (t (e.symm k)).2), ht, ?_⟩
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  change (∑ k, (t (e.symm k)).2 • (μ (t (e.symm k)).1)⁻¹) ≤ _
  rw [← Equiv.sum_comp e]
  simpa [nsmul_eq_mul, div_eq_mul_inv] using hcost

theorem HasSeparatedBudget.contact_bound
    {A : Finset Place} (hA : A.Nonempty) (h : Algebra.trdeg ℂ E = 1)
    {D : Divisor} (hD : ∀ p, 0 ≤ D p)
    (μ : A → ℚ) (hμ : ∀ p, 0 < μ p) {N β : ℚ} (hN : 0 < N)
    {F : TupleSeries (E := E) A ι} (hf : HasSeparatedBudget A h.le D N F)
    (hne : ∃ p, F p ≠ 0)
    (hvan : ∀ p α, Finsupp.weight (fun k => (μ (p k))⁻¹) α < β * N →
      coeff α (F p) = 0) :
    β * (∑ p, μ p) ≤ D.sum (fun _ q => q) := by
  classical
  obtain ⟨p, α, hα, hcost⟩ := hf.exists_low_coeff hA h hD μ hμ hN.le hne
  have hlo := le_of_not_gt (fun hlt => hα (hvan p α hlt))
  have hb : β ≤ D.sum (fun _ q => q) / ∑ p, μ p :=
    (le_of_mul_le_mul_right
      (by simpa only [mul_comm N] using hlo.trans hcost) hN)
  obtain ⟨p, hp⟩ := hA
  let : Nonempty A := ⟨⟨p, hp⟩⟩
  exact (le_div_iff₀ (Finset.sum_pos (fun p _ => hμ p) Finset.univ_nonempty)).mp hb

end

end PiClose
