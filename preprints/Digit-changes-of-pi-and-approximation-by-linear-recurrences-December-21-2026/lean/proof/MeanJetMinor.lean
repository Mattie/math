import MeanMinor
import JetsInterpolation
import Mathlib.Data.Finsupp.Lex
import OAI.NumberTheory.PiExponent.Jets.FormalJetIndices

namespace PiClose

noncomputable section

open scoped BigOperators
open Set Submodule

theorem jetWeight_eq_weight {n : ℕ} (w : Fin n → ℚ) (a : Fin n →₀ ℕ) :
    jetWeight w a = Finsupp.weight w a := by
  simp only [jetWeight, Finsupp.weight_eq_sum, nsmul_eq_mul, mul_comm]

theorem jetWeight_add {n : ℕ} (w : Fin n → ℚ) (a b : Fin n →₀ ℕ) :
    jetWeight w (a + b) = jetWeight w a + jetWeight w b := by
  simp only [jetWeight_eq_weight, map_add]

/-- Exponents ordered by weighted degree, with lexicographic tie breaking. -/
def MeanExp {n : ℕ} (_w : Fin n → ℚ) := Fin n →₀ ℕ

def MeanExp.exponent {n : ℕ} {w : Fin n → ℚ} (a : MeanExp w) : Fin n →₀ ℕ := a

def MeanExp.ofExponent {n : ℕ} {w : Fin n → ℚ} (a : Fin n →₀ ℕ) : MeanExp w := a

instance {n : ℕ} (w : Fin n → ℚ) : LinearOrder (MeanExp w) :=
  LinearOrder.lift' (fun a : MeanExp w => toLex (jetWeight w a.exponent, toLex a.exponent))
    (fun a b h => by have h' := congrArg (fun q => (ofLex q).2) h; exact toLex.injective h')

theorem MeanExp.lt_iff {n : ℕ} {w : Fin n → ℚ} {a b : MeanExp w} :
    a < b ↔ jetWeight w a.exponent < jetWeight w b.exponent ∨
      jetWeight w a.exponent = jetWeight w b.exponent ∧
        toLex a.exponent < toLex b.exponent :=
  Prod.Lex.toLex_lt_toLex

theorem MeanExp.weight_mono {n : ℕ} (w : Fin n → ℚ) :
    Monotone (fun a : MeanExp w => jetWeight w a.exponent) := by
  intro a b hab
  rcases hab.eq_or_lt with rfl | h
  · rfl
  · rcases MeanExp.lt_iff.mp h with h' | ⟨h', _⟩
    · exact h'.le
    · exact h'.le

def meanRationalJetIndexEquiv {n : ℕ} (w : Fin n → ℚ) (hw : ∀ i, 0 < w i) (H : ℚ) :
    {a : Fin n →₀ ℕ // jetWeight w a < H} ≃
      ↥(OAI.PiExponent.strictWeightedSimplex (fun i => (w i : ℝ)) (H : ℝ)) := by
  simpa only [jetWeight_eq_weight] using
    OAI.PiExponent.FormalMatrixBridge.rationalJetIndexEquiv w hw H

@[instance_reducible] def meanJetRowsFintype {n K : ℕ} (v : Fin n → ℚ) (hv : ∀ i, 0 < v i) (H : ℚ) :
    Fintype (JetRows K v H) := by
  letI := Fintype.ofEquiv _ (meanRationalJetIndexEquiv v hv H).symm
  infer_instance

def meanDegreeSet {n : ℕ} (w : Fin n → ℚ) (hw : ∀ i, 0 < w i) (B : ℚ) :
    Finset (MeanExp w) := by
  letI := Fintype.ofEquiv _ (meanRationalJetIndexEquiv w hw (B + 1)).symm
  have hfin : Finite {a : MeanExp w // jetWeight w a.exponent ≤ B} :=
    Finite.of_injective
      (fun a => (⟨a.val.exponent, by linarith [a.property]⟩ :
        {a : Fin n →₀ ℕ // jetWeight w a < B + 1}))
      (fun a b h => Subtype.ext (congrArg (fun q : {a : Fin n →₀ ℕ // jetWeight w a < B + 1} => q.val) h))
  exact (Set.finite_coe_iff.mp hfin).toFinset

@[simp] theorem mem_meanDegreeSet {n : ℕ} {w : Fin n → ℚ} {hw : ∀ i, 0 < w i}
    {B : ℚ} {a : MeanExp w} :
    a ∈ meanDegreeSet w hw B ↔ jetWeight w a.exponent ≤ B :=
  Set.Finite.mem_toFinset _

/-- Apply the formal jet at each centre and extract the indicated coefficient. -/
def meanJetEval {n K : ℕ} {v : Fin n → ℚ} {H : ℚ}
    (J : Fin K → MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPowerSeries (Fin n) ℂ) :
    MvPolynomial (Fin n) ℂ →ₗ[ℂ] (JetRows K v H → ℂ) :=
  LinearMap.pi fun r => (MvPowerSeries.coeff r.2.1).comp (J r.1).toLinearMap

def meanJetColumn {n K : ℕ} {v w : Fin n → ℚ} {H : ℚ}
    (J : Fin K → MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPowerSeries (Fin n) ℂ)
    (a : MeanExp w) : JetRows K v H → ℂ :=
  meanJetEval J (MvPolynomial.monomial a.exponent 1)

theorem columnSpan_eq_top_of_jetInterpolation {n K : ℕ} {v w : Fin n → ℚ}
    (hw : ∀ i, 0 < w i)
    (J : Fin K → MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPowerSeries (Fin n) ℂ)
    {B H : ℚ}
    (h : ∀ q : JetRows K v H → ℂ, ∃ p,
      (∀ a ∈ p.support, jetWeight w a ≤ B) ∧ meanJetEval J p = q) :
    columnSpan (K := ℂ) (meanJetColumn (v := v) (H := H) J) (meanDegreeSet w hw B) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro q _
  obtain ⟨p, hp, rfl⟩ := h q
  rw [p.as_sum, map_sum]
  apply Submodule.sum_mem
  intro a ha
  have hm : MvPolynomial.monomial a (p.coeff a) =
      p.coeff a • MvPolynomial.monomial a (1 : ℂ) := by rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact Submodule.smul_mem _ _ (column_mem_columnSpan (meanJetColumn J)
    (mem_meanDegreeSet.mpr (hp a ha) : MeanExp.ofExponent a ∈ _))

/-- The same finite column set minimizes cost among every independent set of full size. -/
theorem exists_jetGreedyMinor {n K : ℕ} {v w : Fin n → ℚ}
    (hw : ∀ i, 0 < w i)
    (J : Fin K → MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPowerSeries (Fin n) ℂ)
    {B H : ℚ} [Fintype (JetRows K v H)] [DecidableEq (JetRows K v H)]
    (h : ∀ q : JetRows K v H → ℂ, ∃ p,
      (∀ a ∈ p.support, jetWeight w a ≤ B) ∧ meanJetEval J p = q) :
    ∃ b : Finset (MeanExp w), ∃ e : JetRows K v H ≃ ↥b,
      (selectedMinor (meanJetColumn J) (fun r => (e r).val)).det ≠ 0 ∧
      b ⊆ meanDegreeSet w hw B ∧
      LinearIndepOn ℂ (meanJetColumn (v := v) (H := H) J) (b : Set (MeanExp w)) ∧
      (∀ a ∉ b, meanJetColumn J a ∈
        columnSpan (K := ℂ) (meanJetColumn (v := v) (H := H) J) (b.filter (· < a))) ∧
      ∀ t : Finset (MeanExp w), LinearIndepOn ℂ (meanJetColumn (v := v) (H := H) J)
          (t : Set (MeanExp w)) → t.card = b.card →
        (∑ a ∈ b, jetWeight w a.exponent) ≤ ∑ a ∈ t, jetWeight w a.exponent := by
  classical
  let c := meanJetColumn (v := v) (H := H) (w := w) J
  let s := meanDegreeSet w hw B
  have hs : columnSpan (K := ℂ) c s = ⊤ := columnSpan_eq_top_of_jetInterpolation hw J h
  obtain ⟨b, hb⟩ := exists_greedyBasis (K := ℂ) c s
  obtain ⟨e, he⟩ := hb.fullRowMinor hs
  have hskip : ∀ a ∉ b, c a ∈ columnSpan (K := ℂ) c (b.filter (· < a)) := by
    intro a ha
    by_cases has : a ∈ s
    · exact hb.skip a has ha
    · have hfilter : b.filter (· < a) = b := by
        apply Finset.filter_eq_self.mpr
        intro i hi
        have hiB := mem_meanDegreeSet.mp (hb.subset hi)
        have hBa : B < jetWeight w a.exponent :=
          lt_of_not_ge (fun hle => has (mem_meanDegreeSet.mpr hle))
        exact MeanExp.lt_iff.mpr (Or.inl (hiB.trans_lt hBa))
      rw [hfilter, hb.span_eq, hs]
      exact mem_top
  refine ⟨b, e, he, hb.subset, hb.indep, hskip, ?_⟩
  intro t ht hc
  have hall : IsGreedyBasis (K := ℂ) c (s ∪ t) b :=
    ⟨fun a ha => Finset.mem_union_left _ (hb.subset ha), hb.indep, fun a _ => hskip a⟩
  exact hall.sum_le Finset.subset_union_right ht hc _ (MeanExp.weight_mono w)

def meanFullJet {m K : ℕ} (a : Fin m → ℂ) (j : Fin K) :
    MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] MvPowerSeries (Fin (m + 1)) ℂ :=
  OAI.PiExponent.FormalLogJet.formalJet (jetCentres a j)

def meanOrdinaryJet {m K : ℕ} (a : Fin m → ℂ) (j : Fin K) :
    MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPowerSeries (Fin m) ℂ :=
  OAI.PiExponent.OrdinaryAuxiliaryJet.formalJet (jetCentres a j)
theorem meanJetEval_apply {n K : ℕ} {v : Fin n → ℚ} {H : ℚ}
    (J : Fin K → MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPowerSeries (Fin n) ℂ)
    (p : MvPolynomial (Fin n) ℂ) (r : JetRows K v H) :
    meanJetEval J p r = MvPowerSeries.coeff r.2.1 (J r.1 p) := rfl

theorem jetInterpolation_of_weighted {n K : ℕ} {v w : Fin n → ℚ} {c : ℚ}
    {J : Fin K → MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPowerSeries (Fin n) ℂ}
    (h : WeightedJetInterpolation w v c (fun j a p => MvPowerSeries.coeff a (J j p))) :
    ∃ B : ℚ, ∀ H : ℚ, 0 ≤ H → ∀ q : JetRows K v H → ℂ,
      ∃ p, (∀ a ∈ p.support, jetWeight w a ≤ c * H + B) ∧ meanJetEval J p = q := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, fun H hH q => ?_⟩
  obtain ⟨p, hp, hq⟩ := hB H hH q
  exact ⟨p, hp, funext hq⟩
end

end PiClose




