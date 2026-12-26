import MeanFiltration

namespace PiClose

noncomputable section

open scoped BigOperators
open Set Submodule MvPolynomial

variable {n K : ℕ} {v w : Fin n → ℚ}
  {J : Fin K → MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPowerSeries (Fin n) ℂ}

theorem meanMonic_monomial_sub {a : MeanExp w} {q : MvPolynomial (Fin n) ℂ}
    (hq : ∀ b ∈ q.support, (MeanExp.ofExponent b : MeanExp w) < a) :
    MeanMonic a (monomial a.exponent 1 - q) := by
  classical
  refine ⟨?_, ?_⟩
  · have hn : a.exponent ∉ q.support := fun h => (lt_irrefl a) (hq _ h)
    simp [MvPolynomial.coeff_monomial, notMem_support_iff.mp hn]
  · intro b hb
    have hm := support_sub (Fin n) (monomial a.exponent 1) q hb
    rcases Finset.mem_union.mp hm with hm | hm
    · have he : b = a.exponent := by simpa [support_monomial, one_ne_zero] using hm
      subst b
      exact le_rfl
    · exact (hq b hm).le

theorem meanLeadingRelation_of_interp {B H : ℚ} {a : MeanExp w}
    (hB : B < jetWeight w a.exponent)
    (h : ∀ q : JetRows K v H → ℂ, ∃ p,
      (∀ b ∈ p.support, jetWeight w b ≤ B) ∧ meanJetEval J p = q) :
    MeanLeadingRelation J v H a := by
  obtain ⟨q, hq, heq⟩ := h (meanJetColumn J a)
  refine ⟨monomial a.exponent 1 - q, meanMonic_monomial_sub (fun b hb => ?_), ?_⟩
  · exact MeanExp.lt_iff.mpr (Or.inl ((hq b hb).trans_lt hB))
  · apply meanVanishing_iff_eval_eq_zero.mpr
    rw [map_sub, heq]
    exact sub_self _

theorem meanLeadingRelation_iff_mem_span_earlier {H : ℚ} {a : MeanExp w}
    {b : Finset (MeanExp w)}
    (hskip : ∀ i ∉ b, meanJetColumn (v := v) (H := H) J i ∈
      columnSpan (K := ℂ) (meanJetColumn J) (b.filter (· < i))) :
    MeanLeadingRelation J v H a ↔
      meanJetColumn (v := v) (H := H) J a ∈
        columnSpan (K := ℂ) (meanJetColumn J) (b.filter (· < a)) := by
  classical
  let c := meanJetColumn (v := v) (H := H) (w := w) J
  let s := b.filter (· < a)
  constructor
  · rintro ⟨p, hp, hv⟩
    have ha : a.exponent ∈ p.support := mem_support_iff.mpr (by simp [hp.coeff])
    have hz := meanVanishing_iff_eval_eq_zero.mp hv
    have hs : p = monomial a.exponent 1 +
        ∑ i ∈ p.support.erase a.exponent, monomial i (p.coeff i) := by
      calc
        p = ∑ i ∈ p.support, monomial i (p.coeff i) := p.as_sum
        _ = _ := by rw [← Finset.add_sum_erase _ _ ha, hp.coeff]
    rw [hs, map_add, map_sum] at hz
    have he : c a = -∑ i ∈ p.support.erase a.exponent,
        meanJetEval J (monomial i (p.coeff i)) := eq_neg_of_add_eq_zero_left hz
    change c a ∈ columnSpan (K := ℂ) c s
    rw [he]
    apply Submodule.neg_mem
    apply Submodule.sum_mem
    intro i hi
    let ie : MeanExp w := MeanExp.ofExponent i
    have hne : i ≠ a.exponent := Finset.ne_of_mem_erase hi
    have hia : ie < a := lt_of_le_of_ne (hp.support i (Finset.mem_of_mem_erase hi))
      (fun he => hne (congrArg MeanExp.exponent he))
    have hci : c ie ∈ columnSpan (K := ℂ) c s := by
      by_cases hib : ie ∈ b
      · exact column_mem_columnSpan c (Finset.mem_filter.mpr ⟨hib, hia⟩)
      · apply columnSpan_mono c _ (hskip ie hib)
        intro j hj
        obtain ⟨hjb, hji⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨hjb, hji.trans hia⟩
    rw [show monomial i (p.coeff i) = p.coeff i • monomial i (1 : ℂ) by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul]
    exact Submodule.smul_mem _ _ hci
  · intro ha
    have hr : Set.range (fun x : s => c x) = c '' (s : Set (MeanExp w)) := by
      ext y
      exact ⟨fun ⟨x, hx⟩ => ⟨x, x.property, hx⟩, fun ⟨x, hx, he⟩ => ⟨⟨x, hx⟩, he⟩⟩
    change c a ∈ span ℂ (c '' (s : Set (MeanExp w))) at ha
    rw [← hr, Submodule.mem_span_range_iff_exists_fun] at ha
    obtain ⟨d, hd⟩ := ha
    let q : MvPolynomial (Fin n) ℂ := ∑ i : s, monomial i.val.exponent (d i)
    have hq : ∀ i ∈ q.support, (MeanExp.ofExponent i : MeanExp w) < a := by
      intro i hi
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hi)
      have hj' : j.val.exponent = i := by
        have hn := mem_support_iff.mp hj
        rw [MvPolynomial.coeff_monomial] at hn
        by_contra he
        simp [he] at hn
      rw [← hj']
      exact (Finset.mem_filter.mp j.property).2
    refine ⟨monomial a.exponent 1 - q, meanMonic_monomial_sub hq, ?_⟩
    apply meanVanishing_iff_eval_eq_zero.mpr
    rw [map_sub, sub_eq_zero]
    change c a = meanJetEval J q
    dsimp only [q]
    rw [map_sum, ← hd]
    apply Finset.sum_congr rfl
    intro i _
    rw [show monomial i.val.exponent (d i) = d i • monomial i.val.exponent (1 : ℂ) by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul]
    rfl

theorem meanLeadingRelation_iff_notMem_greedy {H : ℚ} {a : MeanExp w}
    {b : Finset (MeanExp w)}
    (hi : LinearIndepOn ℂ (meanJetColumn (v := v) (H := H) J) (b : Set (MeanExp w)))
    (hskip : ∀ i ∉ b, meanJetColumn (v := v) (H := H) J i ∈
      columnSpan (K := ℂ) (meanJetColumn J) (b.filter (· < i))) :
    MeanLeadingRelation J v H a ↔ a ∉ b := by
  rw [meanLeadingRelation_iff_mem_span_earlier hskip]
  refine ⟨fun hm ha => hi.notMem_span ha ?_, hskip a⟩
  apply span_mono _ hm
  rintro _ ⟨i, hi', rfl⟩
  obtain ⟨hib, hia⟩ := Finset.mem_filter.mp hi'
  exact ⟨i, ⟨hib, hia.ne⟩, rfl⟩

end

end PiClose


