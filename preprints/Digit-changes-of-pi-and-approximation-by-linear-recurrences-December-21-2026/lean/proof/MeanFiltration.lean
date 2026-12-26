import MeanJetMinor

namespace PiClose

noncomputable section

open scoped BigOperators
open Set Submodule

instance {n : ℕ} {w : Fin n → ℚ} : Add (MeanExp w) :=
  ⟨fun a b => MeanExp.ofExponent (a.exponent + b.exponent)⟩

@[simp] theorem MeanExp.exponent_add {n : ℕ} {w : Fin n → ℚ}
    (a b : MeanExp w) : (a + b).exponent = a.exponent + b.exponent := rfl

theorem MeanExp.add_lt_add_right {n : ℕ} {w : Fin n → ℚ}
    {a b : MeanExp w} (h : a < b) (c : MeanExp w) :
    a + c < b + c := by
  rw [MeanExp.lt_iff] at h ⊢
  simp only [MeanExp.exponent_add, jetWeight_add, add_lt_add_iff_right, add_left_inj, toLex_add]
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, h'⟩

theorem MeanExp.add_lt_add_left {n : ℕ} {w : Fin n → ℚ}
    {a b : MeanExp w} (h : a < b) (c : MeanExp w) :
    c + a < c + b := by
  have hi (x y : MeanExp w) : x + y = y + x := by
    change x.exponent + y.exponent = y.exponent + x.exponent
    exact add_comm _ _
  rw [hi c a, hi c b]
  exact MeanExp.add_lt_add_right h c

theorem MeanExp.add_le_add {n : ℕ} {w : Fin n → ℚ}
    {a b c d : MeanExp w} (hab : a ≤ b) (hcd : c ≤ d) :
    a + c ≤ b + d := by
  have h₁ : a + c ≤ b + c := by
    rcases hab.eq_or_lt with rfl | h
    · rfl
    · exact (MeanExp.add_lt_add_right h c).le
  have h₂ : b + c ≤ b + d := by
    rcases hcd.eq_or_lt with rfl | h
    · rfl
    · exact (MeanExp.add_lt_add_left h b).le
  exact h₁.trans h₂

/-- Vanishing of all local coefficients below a rational weight cutoff. -/
def MeanVanishing {n K : ℕ}
    (J : Fin K → MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPowerSeries (Fin n) ℂ)
    (v : Fin n → ℚ) (H : ℚ) (p : MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ j a, jetWeight v a < H → MvPowerSeries.coeff a (J j p) = 0

theorem meanVanishing_iff_eval_eq_zero {n K : ℕ}
    {J : Fin K → MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPowerSeries (Fin n) ℂ}
    {v : Fin n → ℚ} {H : ℚ} {p : MvPolynomial (Fin n) ℂ} :
    MeanVanishing J v H p ↔ meanJetEval (v := v) (H := H) J p = 0 := by
  exact ⟨fun h => funext fun r => h r.1 r.2.1 r.2.2,
    fun h j a ha => congrFun h (j, ⟨a, ha⟩)⟩

theorem MeanVanishing.mul {n K : ℕ}
    {J : Fin K → MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPowerSeries (Fin n) ℂ}
    {v : Fin n → ℚ} {H G : ℚ} {p q : MvPolynomial (Fin n) ℂ}
    (hp : MeanVanishing J v H p) (hq : MeanVanishing J v G q) :
    MeanVanishing J v (H + G) (p * q) := by
  classical
  intro j a ha
  rw [map_mul, MvPowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro b hb
  have hsum : b.1 + b.2 = a := Finset.HasAntidiagonal.mem_antidiagonal.mp hb
  rw [← hsum, jetWeight_add] at ha
  by_cases h : jetWeight v b.1 < H
  · simp [hp j b.1 h]
  · have h' : jetWeight v b.2 < G := by linarith [le_of_not_gt h]
    simp [hq j b.2 h']

/-- The polynomial has the specified leading exponent and leading coefficient one. -/
structure MeanMonic {n : ℕ} {w : Fin n → ℚ}
    (a : MeanExp w) (p : MvPolynomial (Fin n) ℂ) : Prop where
  coeff : p.coeff a.exponent = 1
  support : ∀ b ∈ p.support, (MeanExp.ofExponent b : MeanExp w) ≤ a

theorem MeanMonic.mul {n : ℕ} {w : Fin n → ℚ} {a b : MeanExp w}
    {p q : MvPolynomial (Fin n) ℂ} (hp : MeanMonic a p) (hq : MeanMonic b q) :
    MeanMonic (a + b) (p * q) := by
  classical
  constructor
  · rw [MeanExp.exponent_add, MvPolynomial.coeff_mul,
      Finset.sum_eq_single (a.exponent, b.exponent)]
    · simp [hp.coeff, hq.coeff]
    · intro i hi hne
      by_contra hnonzero
      have hsum : i.1 + i.2 = a.exponent + b.exponent := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
      have hi₁ := hp.support i.1 (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hnonzero))
      have hi₂ := hq.support i.2 (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hnonzero))
      have he : (MeanExp.ofExponent i.1 : MeanExp w) + MeanExp.ofExponent i.2 = a + b := hsum
      rcases hi₁.eq_or_lt with h₁ | h₁
      · rcases hi₂.eq_or_lt with h₂ | h₂
        · exact hne (Prod.ext h₁ h₂)
        · have hl := MeanExp.add_lt_add_left h₂ a
          rw [h₁] at he
          exact hl.ne he
      · have hl := (MeanExp.add_lt_add_right h₁ (MeanExp.ofExponent i.2)).trans_le
          (MeanExp.add_le_add (le_refl a) hi₂)
        exact hl.ne he
    · simp
  · intro c hc
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hc)
    rw [← hij]
    exact MeanExp.add_le_add (hp.support i hi) (hq.support j hj)

def MeanLeadingRelation {n K : ℕ} {w : Fin n → ℚ}
    (J : Fin K → MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPowerSeries (Fin n) ℂ)
    (v : Fin n → ℚ) (H : ℚ) (a : MeanExp w) : Prop :=
  ∃ p, MeanMonic a p ∧ MeanVanishing J v H p

theorem MeanLeadingRelation.mul {n K : ℕ} {v w : Fin n → ℚ}
    {J : Fin K → MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPowerSeries (Fin n) ℂ}
    {H G : ℚ} {a b : MeanExp w}
    (ha : MeanLeadingRelation J v H a) (hb : MeanLeadingRelation J v G b) :
    MeanLeadingRelation J v (H + G) (a + b) := by
  obtain ⟨p, hp, hvp⟩ := ha
  obtain ⟨q, hq, hvq⟩ := hb
  exact ⟨p * q, hp.mul hq, hvp.mul hvq⟩

end

end PiClose

