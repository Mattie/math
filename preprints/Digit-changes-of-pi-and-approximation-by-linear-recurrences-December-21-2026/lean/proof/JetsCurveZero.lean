import JetsProductZero
import OAI.NumberTheory.PiExponent.Geometry.CurveContactSum
import OAI.NumberTheory.PiExponent.Geometry.PlaceLocalRing

namespace PiClose

open scoped BigOperators
open OAI OAI.PiExponent
open CurveValuationCenter WeightedPolynomialPole PolynomialPoleBound CurveContactSum

noncomputable section

variable {E : Type*} [Field E] [Algebra ℂ E]

local notation "Place" => NormalizedPlace ℂ E

def markedRegularRing (A : Finset Place) : Subalgebra ℂ E :=
  ⨅ p : A, (IsScalarTower.toAlgHom ℂ (PlaceValuationRing.ring p.1) E).range

abbrev markedRegular (A : Finset Place) : Submodule ℂ E := (markedRegularRing A).toSubmodule

def atMarked (A : Finset Place) (p : A) :
    markedRegular A →ₗ[ℂ] PlaceValuationRing.ring p.1 where
  toFun f := ⟨f.1, by
    have hf : f.1 ∈ (IsScalarTower.toAlgHom ℂ
        (PlaceValuationRing.ring p.1) E).toLinearMap.range :=
      (iInf_le _ p : markedRegularRing A ≤ _) f.2
    obtain ⟨g, hg⟩ := hf
    change (g : E) = f.1 at hg
    rw [← hg]
    exact g.2⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' c f := by
    apply Subtype.ext
    change c • (f : E) = ((c • (⟨(f : E), _⟩ : PlaceValuationRing.ring p.1)) :
      PlaceValuationRing.ring p.1)
    simp [Algebra.smul_def]

def atMarkedAlg (A : Finset Place) (p : A) :
    markedRegularRing A →ₐ[ℂ] PlaceValuationRing.ring p.1 where
  toFun := atMarked A p
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_zero' := map_zero (atMarked A p)
  map_add' := map_add (atMarked A p)
  commutes' _ := Subtype.ext rfl

def markedExpansion [Algebra.EssFiniteType ℂ E] (A : Finset Place)
    (h : Algebra.trdeg ℂ E ≤ 1) (p : A) : markedRegularRing A →ₐ[ℂ] PowerSeries ℂ :=
  (PlaceLocalRing.expansion h p.1).comp (atMarkedAlg A p)

def markedTaylor [Algebra.EssFiniteType ℂ E] (A : Finset Place) (h : Algebra.trdeg ℂ E ≤ 1) :
    markedRegular A →ₗ[ℂ] (A × ℕ → ℂ) where
  toFun f t := PowerSeries.coeff t.2 (PlaceLocalRing.expansion h t.1.1 (atMarked A t.1 f))
  map_add' x y := by
    ext t
    simp
  map_smul' c x := by
    ext t
    simp [Algebra.smul_def]

def poleSpace (A : Finset Place) (D : Place →₀ ℚ) (d : ℕ) :
    Submodule ℂ (markedRegular A) where
  carrier := {f | ∀ p, (((-(d : ℝ)) * (D p : ℝ) : ℝ) : WithTop ℝ) ≤
    realValuation p.valuation (f : E)}
  zero_mem' := by
    intro p
    simp
  add_mem' {f g} hf hg p :=
    (le_min (hf p) (hg p)).trans ((realValuation p.valuation).map_add _ _)
  smul_mem' c f hf p := by
    change _ ≤ realValuation p.valuation (c • (f : E))
    rw [Algebra.smul_def]
    rw [(realValuation p.valuation).map_mul]
    exact (hf p).trans (le_add_of_nonneg_left (constants_real_nonneg p c))

theorem poleSpace_mono (A : Finset Place) (D : Place →₀ ℚ)
    (hD : ∀ p, 0 ≤ D p) : Monotone (poleSpace A D) := by
  intro a b hab f hf p
  have hD' : (0 : ℝ) ≤ (D p : ℝ) := by exact_mod_cast hD p
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  refine le_trans (WithTop.coe_le_coe.mpr ?_) (hf p)
  exact mul_le_mul_of_nonneg_right (neg_le_neg hab') hD'

variable [Algebra.EssFiniteType ℂ E]

theorem expansion_order_toNat (A : Finset Place) (h : Algebra.trdeg ℂ E ≤ 1)
    (p : A) (f : markedRegular A) (hf : (f : E) ≠ 0) :
    ((PlaceLocalRing.expansion h p.1 (atMarked A p f)).order.toNat : ℤ) =
      coordinateOrder p.1.valuation (f : E) := by
  rw [PlaceLocalRing.expansion_order, coordinateOrder, dite_eq_right hf]
  apply WithTop.coe_injective
  rw [WeightedCurveDegree.coe_integerOrder]
  change _ = p.1.valuation (f : E)
  let g := atMarked A p f
  have hg : g ≠ 0 := by
    intro hg
    apply hf
    exact congrArg (fun a : PlaceValuationRing.ring p.1 => (a : E)) hg
  have hmap : algebraMap (PlaceValuationRing.ring p.1) E g = (f : E) := rfl
  rw [PlaceValuationRing.valuation_eq_fractionAddValuation, ← hmap,
    CurveLocalOrder.fractionAddValuation_algebraMap, CurveLocalOrder.localAddValuation_apply]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (fun ht =>
    hg (IsDiscreteValuationRing.addVal_eq_top_iff.mp ht))
  change (((IsDiscreteValuationRing.addVal (PlaceValuationRing.ring p.1) g).toNat : ℤ) :
    WithTop ℤ) = _
  rw [← hn]
  simp

theorem one_factor_pole_zero (A : Finset Place) (hA : A.Nonempty)
    (h : Algebra.trdeg ℂ E = 1) (D : Place →₀ ℚ) (hD : ∀ p, 0 ≤ D p)
    (μ : A → ℚ) (hμ : ∀ p, 0 < μ p)
    (d : ℕ) (f : markedRegular A) (hf : f ∈ poleSpace A D d)
    (hne : (f : E) ≠ 0) :
    ∃ t : A × ℕ, markedTaylor A h.le f t ≠ 0 ∧
      (t.2 : ℚ) / μ t.1 ≤ d * (D.sum (fun _ q => q) / ∑ p, μ p) := by
  classical
  let hfinite := CurveParameterFinite.finite_over_every_parameter ℂ E h
  let z := coordinateOrderDivisor hfinite (f : E)
  let S : ℚ := ∑ p, μ p
  let Δ : ℚ := D.sum (fun _ q => q)
  let B : ℚ := d * (Δ / S)
  let ord (p : A) := (PlaceLocalRing.expansion h.le p.1 (atMarked A p f)).order.toNat
  have hnz (p : A) : markedTaylor A h.le f (p, ord p) ≠ 0 := by
    change PowerSeries.coeff (ord p) (PlaceLocalRing.expansion h.le p.1 (atMarked A p f)) ≠ 0
    apply PowerSeries.coeff_order
    intro hz
    have hg := PlaceLocalRing.expansion_injective h.le p.1 (hz.trans (map_zero _).symm)
    apply hne
    exact congrArg (fun g : PlaceValuationRing.ring p.1 => (g : E)) hg
  by_contra hbad
  push Not at hbad
  have hlt (p : A) : B * μ p < (ord p : ℚ) :=
    (lt_div_iff₀ (hμ p)).mp (hbad (p, ord p) (hnz p))
  have hS : 0 < S := by
    obtain ⟨p, hp⟩ := hA
    let : Nonempty A := ⟨⟨p,hp⟩⟩
    exact Finset.sum_pos (fun p _ => hμ p) Finset.univ_nonempty
  have hglobal (p : Place) : -(d : ℝ) * (D p : ℝ) ≤ (z p : ℝ) := by
    have hp := hf p
    rw [realValuation_of_ne_zero _ _ hne, WithTop.coe_le_coe] at hp
    simpa only [z, coordinateOrderDivisor_apply] using hp
  have hzsum : z.sum (fun _ n => n) = 0 := coordinateOrderDivisor_degree_zero hfinite _
  let T := A ∪ z.support ∪ D.support
  have hAT : A ⊆ T := by intro p hp; simp [T, hp]
  have hzT : z.support ⊆ T := by intro p hp; simp [T, hp]
  have hDT : D.support ⊆ T := by intro p hp; simp [T, hp]
  have hsumz : ∑ p ∈ T, (z p : ℚ) = 0 := by
    have hsum : ∑ p ∈ T, z p = 0 :=
      (z.sum_of_support_subset hzT (fun _ n => n) (by simp)).symm.trans hzsum
    exact_mod_cast hsum
  have hsumD : ∑ p ∈ T, D p = Δ :=
    (D.sum_of_support_subset hDT (fun _ q => q) (by simp)).symm
  have hcomp : ∑ p : A, (ord p : ℚ) = ∑ p ∈ A, (z p : ℚ) := by
    rw [← Finset.sum_coe_sort A (fun p => (z p : ℚ))]
    apply Finset.sum_congr rfl
    intro p _
    exact_mod_cast (expansion_order_toNat A h.le p f hne).trans
      (coordinateOrderDivisor_apply hfinite (f : E) p.1).symm
  have hlt' : B * S < ∑ p ∈ A, (z p : ℚ) := by
    rw [← hcomp]
    change B * (∑ p, μ p) < _
    rw [Finset.mul_sum]
    obtain ⟨p,hp⟩ := hA
    let : Nonempty A := ⟨⟨p,hp⟩⟩
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun p _ => hlt p)
  have hle : ∑ p ∈ A, (z p : ℚ) ≤ d * Δ := by
    calc
      _ ≤ ∑ p ∈ A, ((z p : ℚ) + d * D p) := by
        apply Finset.sum_le_sum
        intro p _
        exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (hD p))
      _ ≤ ∑ p ∈ T, ((z p : ℚ) + d * D p) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hAT
        intro p _ _
        have hp : -(d : ℚ) * D p ≤ (z p : ℚ) := by exact_mod_cast hglobal p
        linarith
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsumz, hsumD, zero_add]
  have heq : B * S = d * Δ := by
    dsimp [B]
    field_simp
  linarith

/-- Weighted product zero estimate on the marked branches of a curve.
The weights in the pole budgets are measured in common integer units. -/
theorem curve_product_zero (A : Finset Place) (hA : A.Nonempty)
    (h : Algebra.trdeg ℂ E = 1) (D : Place →₀ ℚ) (hD : ∀ p, 0 ≤ D p)
    (μ : A → ℚ) (hμ : ∀ p, 0 < μ p)
    {I : Type*} [Fintype I] (n N : ℕ) (a : I → ℂ)
    (b : I → Fin n → ℕ) (f : I → Fin n → markedRegular A)
    (hb : ∀ i, ∑ k, b i k ≤ N)
    (hf : ∀ i k, f i k ∈ poleSpace A D (b i k))
    (hne : ∃ t, separatedCoeff a (fun i k => markedTaylor A h.le (f i k)) t ≠ 0) :
    ∃ t, separatedCoeff a (fun i k => markedTaylor A h.le (f i k)) t ≠ 0 ∧
      ∑ k, ((t k).2 : ℚ) / μ (t k).1 ≤
        N * (D.sum (fun _ q => q) / ∑ p, μ p) := by
  let T := markedTaylor A h.le
  have hDsum : 0 ≤ D.sum (fun _ q => q) :=
    Finset.sum_nonneg (fun p _ => hD p)
  have hμsum : 0 ≤ ∑ p, μ p :=
    Finset.sum_nonneg (fun p _ => (hμ p).le)
  apply product_zero_of_one_factor
    (fun d => (poleSpace A D d).map T)
    (fun _ _ hmn => Submodule.map_mono (poleSpace_mono A D hD hmn))
    (fun t => (t.2 : ℚ) / μ t.1) _ (div_nonneg hDsum hμsum) _ n N a b
    (fun i k => T (f i k)) hb _ hne
  · rintro d g ⟨f, hf, rfl⟩ hfg
    apply one_factor_pole_zero A hA h D hD μ hμ d f hf
    intro hf0
    have heq : f = 0 := Subtype.ext hf0
    exact hfg (by rw [heq, map_zero])
  · intro i k
    exact ⟨f i k, hf i k, rfl⟩

private theorem integral_after_scaling {J : Type*} [Fintype J]
    (r : J → ℚ) (hr : ∀ j, 0 ≤ r j) :
    ∃ L : ℕ, 0 < L ∧ ∃ b : J → ℕ, ∀ j, (b j : ℚ) = L * r j := by
  classical
  let L := ∏ j, (r j).den
  have hL : 0 < L := Finset.prod_pos (fun j _ => (r j).den_pos)
  have hex (j : J) : ∃ b : ℕ, (b : ℚ) = L * r j := by
    obtain ⟨a, ha⟩ : (r j).den ∣ L := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    refine ⟨a * (r j).num.toNat, ?_⟩
    have hn : 0 ≤ (r j).num := (Rat.num_nonneg).mpr (hr j)
    push_cast
    have heq : ((r j).num.toNat : ℚ) = (r j).num := by
      exact_mod_cast Int.toNat_of_nonneg hn
    rw [heq, ha, Nat.cast_mul]
    have hd : ((r j).den : ℚ) ≠ 0 := by exact_mod_cast (r j).den_ne_zero
    have hnum : ((r j).den : ℚ) * r j = (r j).num := by
      rw [mul_comm]
      exact (eq_div_iff hd).mp (r j).num_div_den.symm
    linear_combination - (a : ℚ) * hnum
  choose b hb using hex
  exact ⟨L, hL, b, hb⟩

/-- Rational version of the product zero estimate for weighted pole budgets. -/
theorem curve_product_zero_rat (A : Finset Place) (hA : A.Nonempty)
    (h : Algebra.trdeg ℂ E = 1) (D : Place →₀ ℚ) (hD : ∀ p, 0 ≤ D p)
    (μ : A → ℚ) (hμ : ∀ p, 0 < μ p)
    {I : Type*} [Fintype I] (n : ℕ) (N : ℚ) (hN : 0 ≤ N) (a : I → ℂ)
    (b : I → Fin n → ℚ) (hb0 : ∀ i k, 0 ≤ b i k)
    (f : I → Fin n → markedRegular A)
    (hb : ∀ i, ∑ k, b i k ≤ N)
    (hf : ∀ i k (p : Place),
      ((-(b i k : ℝ) * (D p : ℝ) : ℝ) : WithTop ℝ) ≤ realValuation p.valuation (f i k : E))
    (hne : ∃ t, separatedCoeff a (fun i k => markedTaylor A h.le (f i k)) t ≠ 0) :
    ∃ t, separatedCoeff a (fun i k => markedTaylor A h.le (f i k)) t ≠ 0 ∧
      ∑ k, ((t k).2 : ℚ) / μ (t k).1 ≤
        N * (D.sum (fun _ q => q) / ∑ p, μ p) := by
  classical
  let r : Option (I × Fin n) → ℚ := fun j => j.elim N (fun ik => b ik.1 ik.2)
  have hr (j) : 0 ≤ r j := by cases j with
    | none => exact hN
    | some ik => exact hb0 ik.1 ik.2
  obtain ⟨L, hL, B, hB⟩ := integral_after_scaling r hr
  let D' := (L : ℚ)⁻¹ • D
  have hL' : (0 : ℚ) < L := by exact_mod_cast hL
  have hL'' : (0 : ℝ) < L := by exact_mod_cast hL
  have hD' (p : Place) : 0 ≤ D' p := by
    simp only [D', Finsupp.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hL'.le) (hD p)
  have hBnone : (B none : ℚ) = L * N := hB none
  have hBsome (i : I) (k : Fin n) : (B (some (i,k)) : ℚ) = L * b i k := hB _
  have hb' (i : I) : ∑ k, B (some (i,k)) ≤ B none := by
    have hq : (∑ k, (B (some (i,k)) : ℚ)) ≤ B none := by
      simp_rw [hBsome, hBnone, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hb i) hL'.le
    exact_mod_cast hq
  have hf' (i : I) (k : Fin n) : f i k ∈ poleSpace A D' (B (some (i,k))) := by
    intro p
    have heq : (B (some (i,k)) : ℝ) = L * (b i k : ℝ) := by exact_mod_cast hBsome i k
    change ((-(B (some (i,k)) : ℝ) * (D' p : ℝ) : ℝ) : WithTop ℝ) ≤ _
    simp only [D', Finsupp.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast]
    rw [heq, show -(L * (b i k : ℝ)) * ((L : ℝ)⁻¹ * (D p : ℝ)) =
      -(b i k : ℝ) * (D p : ℝ) by field_simp]
    exact hf i k p
  obtain ⟨t, ht, hcost⟩ := curve_product_zero A hA h D' hD' μ hμ n (B none) a
    (fun i k => B (some (i,k))) f hb' hf' hne
  refine ⟨t, ht, hcost.trans_eq ?_⟩
  have hsum : D'.sum (fun _ q => q) = (L : ℚ)⁻¹ * D.sum (fun _ q => q) := by
    change ((L : ℚ)⁻¹ • D).sum _ = _
    rw [Finsupp.sum_smul_index' (fun _ => rfl)]
    simp [Finsupp.sum, Finset.mul_sum, smul_eq_mul]
  rw [hBnone, hsum]
  field_simp

end

end PiClose
