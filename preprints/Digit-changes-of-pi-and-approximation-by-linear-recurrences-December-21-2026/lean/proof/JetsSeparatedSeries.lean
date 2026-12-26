import JetsJacobian
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace PiClose

open scoped BigOperators
open MvPowerSeries Finsupp

noncomputable section

variable {𝕜 ι : Type*} [Field 𝕜] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private theorem embDomain_unit (i : ι) (n : ℕ) :
    Finsupp.embDomain (⟨fun _ : Unit => i, fun _ _ _ => Subsingleton.elim _ _⟩ : Unit ↪ ι)
      (Finsupp.single () n) = Finsupp.single i n := by
  rw [embDomain_single]
  rfl

omit [Fintype ι] in
theorem coeff_one_variable (i : ι) (f : PowerSeries 𝕜) (d : ι →₀ ℕ) :
    coeff d (f.toMvPowerSeries i) =
      if d = Finsupp.single i (d i) then PowerSeries.coeff (d i) f else 0 := by
  let e : Unit ↪ ι := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  by_cases hd : d = Finsupp.single i (d i)
  · rw [ite_eq_left hd]
    conv_lhs => rw [hd, ← embDomain_unit i]
    exact coeff_embDomain_rename e f _
  · rw [ite_eq_right hd]
    apply coeff_rename_eq_zero
    rintro ⟨s, hs⟩
    have hs' : s = Finsupp.single () (s ()) := by
      apply Finsupp.ext
      rintro ⟨⟩
      simp
    rw [hs', mapDomain_single] at hs
    apply hd
    rw [← hs]
    simp

theorem coeff_separated_prod (f : ι → PowerSeries 𝕜) (d : ι →₀ ℕ) :
    coeff d (∏ i, (f i).toMvPowerSeries i) = ∏ i, PowerSeries.coeff (d i) (f i) := by
  classical
  rw [coeff_prod]
  let l : ι →₀ (ι →₀ ℕ) := Finsupp.equivFunOnFinite.symm (fun i => Finsupp.single i (d i))
  have hl (i) : l i = Finsupp.single i (d i) := rfl
  have hsum : ∑ i, l i = d := by
    simp_rw [hl]
    rw [← Finsupp.sum_fintype _ _ (by simp)]
    exact Finsupp.sum_single d
  have hlmem : l ∈ Finset.finsuppAntidiag Finset.univ d := by
    simp [hsum]
  rw [Finset.sum_eq_single l]
  · apply Finset.prod_congr rfl
    intro i _
    rw [coeff_one_variable, hl]
    simp
  · intro b hb hbl
    have hs : ∑ i, b i = d := (Finset.mem_finsuppAntidiag.mp hb).1
    by_contra hprod
    have hshape (i) : b i = Finsupp.single i (b i i) := by
      by_contra hne
      have hz : coeff (b i) ((f i).toMvPowerSeries i) = 0 := by
        rw [coeff_one_variable, ite_eq_right hne]
      exact hprod (Finset.prod_eq_zero (Finset.mem_univ i) hz)
    apply hbl
    ext i j
    have heq := congrArg (fun q : ι →₀ ℕ => q i) hs
    simp only [Finsupp.finsetSum_apply] at heq
    have hdiag : b i i = d i := by
      rw [← heq, Finset.sum_eq_single i]
      · intro k _ hk
        rw [hshape k, Finsupp.single_eq_of_ne (Ne.symm hk)]
      · simp
    rw [hl, hshape i, hdiag]
  · exact fun h => (h hlmem).elim

omit [Fintype ι] in
theorem pderiv_one_variable (i j : ι) (f : PowerSeries 𝕜) :
    pderiv i (f.toMvPowerSeries j) =
      if i = j then (PowerSeries.derivative f).toMvPowerSeries j else 0 := by
  classical
  ext d
  rw [coeff_pderiv, coeff_one_variable]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, coeff_one_variable, PowerSeries.coeff_derivative]
    have heq : (d + Finsupp.single i 1 =
        Finsupp.single i ((d + Finsupp.single i 1 : ι →₀ ℕ) i)) ↔
        d = Finsupp.single i (d i) := by
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_add, add_left_inj]
    simp only [heq]
    split_ifs <;> simp [Finsupp.add_apply]
  · rw [ite_eq_right hij, map_zero]
    have hn : d + Finsupp.single i 1 ≠
        Finsupp.single j ((d + Finsupp.single i 1 : ι →₀ ℕ) j) := by
      intro hh
      have hi := congrArg (fun q : ι →₀ ℕ => q i) hh
      simp [Finsupp.add_apply, Finsupp.single_eq_of_ne hij] at hi
    rw [ite_eq_right hn, zero_mul]

private def dotLinear (a : ι → 𝕜) : (ι → 𝕜) →ₗ[𝕜] 𝕜 where
  toFun v := ∑ i, v i * a i
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by simp [mul_assoc, ← Finset.mul_sum]

private theorem dotLinear_single (a : ι → 𝕜) (i : ι) :
    dotLinear a (Pi.single i 1) = a i := by
  change ∑ j, (Pi.single (M := fun _ : ι => 𝕜) i 1) j * a j = a i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private theorem exists_coeff_minor (f : ι → PowerSeries 𝕜) (hf : LinearIndependent 𝕜 f) :
    ∃ k : ι → ℕ, (Matrix.of (fun i j => PowerSeries.coeff (k i) (f j))).det ≠ 0 := by
  classical
  let row (n : ℕ) (i : ι) : 𝕜 := PowerSeries.coeff n (f i)
  let L := Submodule.span 𝕜 (Set.range row)
  have hL : ⊤ ≤ L := by
    intro v _
    by_contra hv
    obtain ⟨g, hgv, hg⟩ := Submodule.exists_le_ker_of_notMem hv
    let c (i : ι) := g (Pi.single i 1)
    have hgc (w : ι → 𝕜) : g w = dotLinear c w := by
      have hw : (∑ i, w i • Pi.single i (1 : 𝕜)) = w := by
        ext i
        simp [Pi.single_apply, Pi.smul_apply]
      conv_lhs => rw [← hw, map_sum]
      simp [dotLinear, c]
    have hz : ∑ i, c i • f i = 0 := by
      apply (PowerSeries.forall_coeff_eq_zero _).mp
      intro n
      have hzero := hg (Submodule.subset_span (Set.mem_range_self n) : row n ∈ L)
      change g (row n) = 0 at hzero
      rw [hgc] at hzero
      simpa [row, dotLinear, mul_comm] using hzero
    have hc := Fintype.linearIndependent_iff.mp hf c hz
    apply hgv
    rw [hgc]
    simp [dotLinear, hc]
  let b := Module.Basis.ofSpan hL
  let e := (Pi.basisFun 𝕜 ι).indexEquiv b
  let b' := b.reindex e.symm
  have hk (i : ι) : ∃ k, row k = b' i := by
    apply Module.Basis.ofSpan_subset hL
    exact ⟨e i, by simp [b', b]⟩
  choose k hk using hk
  refine ⟨k, Matrix.separatingRight_iff_det_ne_zero.mp ?_⟩
  rw [Matrix.separatingRight_iff_forall_mulVec_eq_zero]
  intro a ha
  have hz : dotLinear a = 0 := by
    apply b'.ext
    intro i
    have hi := congrFun ha i
    rw [← hk i]
    exact hi
  ext i
  have hi := congrArg (fun L : (ι → 𝕜) →ₗ[𝕜] 𝕜 => L (Pi.single i 1)) hz
  exact (dotLinear_single a i).symm.trans hi

/-- Independent one-variable series give a nonzero determinant when each
row uses a distinct formal variable. -/
theorem separated_series_det_ne_zero (f : ι → PowerSeries 𝕜) (hf : LinearIndependent 𝕜 f) :
    (Matrix.of (fun i j => (f j).toMvPowerSeries i)).det ≠ 0 := by
  classical
  obtain ⟨k, hk⟩ := exists_coeff_minor f hf
  let d : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm k
  have heq : coeff d (Matrix.of (fun i j => (f j).toMvPowerSeries i)).det =
      (Matrix.of (fun i j => PowerSeries.coeff (k i) (f j))).det := by
    simp only [Matrix.det_apply, Matrix.of_apply, Units.smul_def, map_sum, map_zsmul]
    apply Finset.sum_congr rfl
    intro σ _
    congr 1
    have hp :
        (∏ i, (f i).toMvPowerSeries (σ i)) = ∏ i, (f (σ.symm i)).toMvPowerSeries i := by
      simpa using (Equiv.prod_comp σ (fun i => (f (σ.symm i)).toMvPowerSeries i))
    rw [hp, coeff_separated_prod]
    exact (by
      simpa [d] using
        (Equiv.prod_comp σ (fun i => PowerSeries.coeff (k i) (f (σ.symm i)))).symm)
  intro h
  exact hk (by simpa [h] using heq.symm)

/-- The additive map from independent formal branches is dominant. -/
theorem additive_branch_aeval_injective [CharZero 𝕜] (x : ι → PowerSeries 𝕜)
    (hx : LinearIndependent 𝕜 (fun i => PowerSeries.derivative (x i))) :
    Function.Injective (MvPolynomial.aeval (R := 𝕜)
      (fun j => ∑ i : ι, (x j).toMvPowerSeries i)) := by
  apply aeval_injective_of_derivation_det_ne_zero _ (fun i => pderiv i)
  convert separated_series_det_ne_zero _ hx using 2
  ext i j
  simp only [Matrix.of_apply, map_sum, pderiv_one_variable]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hij
    simp [hij.symm]
  · simp

/-- For the mixed group, logarithmic differentiation removes the common
multiplicative coordinate from its Jacobian column. -/
theorem mixed_branch_aeval_injective [CharZero 𝕜]
    (x : ι → PowerSeries 𝕜) (y : (PowerSeries 𝕜)ˣ)
    (hx : LinearIndependent 𝕜 (fun j : Option ι =>
      j.elim (PowerSeries.derivative (y : PowerSeries 𝕜) * (↑y⁻¹ : PowerSeries 𝕜))
        (fun j => PowerSeries.derivative (x j)))) :
    Function.Injective (MvPolynomial.aeval (R := 𝕜) (fun j : Option ι =>
      j.elim (∏ i : Option ι, (y : PowerSeries 𝕜).toMvPowerSeries i)
        (fun j => ∑ i : Option ι, (x j).toMvPowerSeries i))) := by
  classical
  let f (j : Option ι) := j.elim
    (PowerSeries.derivative (y : PowerSeries 𝕜) * (↑y⁻¹ : PowerSeries 𝕜))
    (fun j => PowerSeries.derivative (x j))
  let z (j : Option ι) := j.elim
    (∏ i : Option ι, (y : PowerSeries 𝕜).toMvPowerSeries i)
    (fun j => ∑ i : Option ι, (x j).toMvPowerSeries i)
  let A : Matrix (Option ι) (Option ι) (MvPowerSeries (Option ι) 𝕜) :=
    Matrix.of (fun i j => (f j).toMvPowerSeries i)
  let s (j : Option ι) : MvPowerSeries (Option ι) 𝕜 := j.elim (z none) (fun _ => 1)
  have hz (i j : Option ι) : pderiv i (z j) = A i j * s j := by
    cases j with
    | some j =>
      simp only [z, A, f, s, Option.elim_some, Matrix.of_apply, mul_one, map_sum, pderiv_one_variable]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk
        simp [hk.symm]
      · simp
    | none =>
      let yy (k : Option ι) := (y : PowerSeries 𝕜).toMvPowerSeries k
      have hei : i ∈ (Finset.univ : Finset (Option ι)) := Finset.mem_univ i
      have hsplit : z none = yy i * ∏ k ∈ Finset.univ.erase i, yy k :=
        (Finset.mul_prod_erase _ _ hei).symm
      have hrest : pderiv i (∏ k ∈ Finset.univ.erase i, yy k) = 0 := by
        have hder (F : Finset (Option ι)) (hF : i ∉ F) :
            pderiv i (∏ k ∈ F, yy k) = 0 := by
          induction F using Finset.induction_on with
          | empty => simp
          | insert k F hk ih =>
            have hik : i ≠ k := fun he => hF (he ▸ Finset.mem_insert_self _ _)
            have hiF : i ∉ F := fun hi => hF (Finset.mem_insert_of_mem hi)
            rw [Finset.prod_insert hk, Derivation.leibniz, ih hiF]
            simp [yy, pderiv_one_variable, hik]
        exact hder _ (Finset.notMem_erase _ _)
      have hmul : (↑y⁻¹ : PowerSeries 𝕜) * y = 1 := Units.inv_mul y
      rw [hsplit, Derivation.leibniz, hrest, smul_zero, zero_add]
      simp only [smul_eq_mul, yy, pderiv_one_variable, ite_true,
        A, Matrix.of_apply, s, f, Option.elim_none, map_mul]
      conv_rhs =>
        arg 2
        rw [hsplit]
      simp only [yy]
      rw [mul_assoc, ← mul_assoc ((PowerSeries.toMvPowerSeries i) (↑y⁻¹ : PowerSeries 𝕜)),
        ← map_mul, hmul, map_one, one_mul]
      ring
  apply aeval_injective_of_derivation_det_ne_zero z (fun i => pderiv i)
  change (Matrix.of (fun i j => pderiv i (z j))).det ≠ 0
  simp_rw [hz]
  simp_rw [mul_comm (A _ _) (s _)]
  rw [Matrix.det_mul_row]
  refine mul_ne_zero ?_ (separated_series_det_ne_zero f hx)
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  cases j with
  | some j => simp [s]
  | none =>
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact (map_ne_zero_iff _ (PowerSeries.toMvPowerSeries_injective i)).mpr y.ne_zero

end

end PiClose
