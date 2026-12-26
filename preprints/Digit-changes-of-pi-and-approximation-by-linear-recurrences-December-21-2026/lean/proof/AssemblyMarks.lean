import AssemblyExtra
import JetsCurveProduct
import MarksExpansion

/-! Image coordinates, changes of basis and weighted orders on marked places. -/
namespace PiClose
open MvPowerSeries Filter OAI.PiExponent
noncomputable section
variable {m K : ℕ} {E : Type*} [Field E] [Algebra ℂ E] [Algebra.EssFiniteType ℂ E]

theorem positive_rat_cutoff {P : ℝ → Prop} (h : ∀ᶠ t in atTop, P t) :
    ∃ N : ℚ, 0 < N ∧ P (N:ℝ) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 T)
  have hp : (0:ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
  refine ⟨n,by exact_mod_cast hp,hT _ ?_⟩
  rw [Rat.cast_natCast]
  exact (le_max_right 0 T).trans hn.le

def productJetWeight (κ : ℚ) (x u : Fin m → ℚ) : Fin (m+1) → ℚ :=
  Fin.cons κ (fun i => u i*x i)

theorem productJetWeight_pos {x u : Fin m → ℚ} {κ c : ℚ} (hκ : 0 < κ)
    (h : ProductGap m K x u c) : ∀ i, 0 < productJetWeight κ x u i := by
  intro i
  cases i using Fin.cases with
  | zero => simpa [productJetWeight] using hκ
  | succ i =>
    simpa [productJetWeight] using mul_pos (bases_u_pos h i) (h.weight_pos i)

namespace MarksCurve
variable (C : MarksCurve E m K) (p₀ : C.places)
    (S : ProductCoordinateBases (C.productX p₀))
    {x u : Fin m → ℚ} {κ w c β : ℚ}

def shiftedCentre (p : C.places) (i : Fin m) : ℂ :=
  C.c (C.centre p) i - C.c (C.centre p₀) i

def imageCentre (a : Fin m → ℂ) {n : ℕ} (j : BasesImageCentre n K) (i : Fin S.dim) : ℂ :=
  ((j.val:ℂ) - (n:ℂ) * (C.centre p₀).val) * a (S.highIndex i)

theorem imageCentre_eq {a : Fin m → ℂ} (hj : C.c = jetCentres a) {n : ℕ}
    (p : Fin n → C.places) :
    C.imageCentre p₀ S a (n:=n) (basesCentreSum (fun k => C.centre (p k))) =
      (fun i => ∑ k, C.shiftedCentre p₀ (p k) (S.highIndex i)) := by
  funext i
  unfold imageCentre shiftedCentre
  rw [← basesCentreSum_translate]
  simp only [hj,jetCentres,sub_mul]

theorem transition_expansion (p : C.places) (j : Fin S.dim) :
    C.seriesB p₀ S p j = ∑ i, PowerSeries.C (S.transition j i) * C.seriesE p₀ S p i := by
  rw [← C.series_change_basis p₀ S p j]
  exact Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _

theorem ordinary_contact_at (hy : C.z 0 = 1) (hκ : 0 < κ)
    (h : ProductGap m K x u c) (p : C.places) (i : Fin S.dim) (n : ℕ)
    (hn : (n:ℚ) < u (S.highIndex i) * x (S.highIndex i) * C.mu (productJetWeight κ x u) p) :
    PowerSeries.coeff n (C.seriesE p₀ S p i -
      PowerSeries.C (C.shiftedCentre p₀ p (S.highIndex i))) = 0 := by
  have hh := C.jet_coeff_zero _ (productJetWeight_pos hκ h) p (S.highIndex i).val.succ n
    (by simpa [productJetWeight,mul_comm] using hn)
  rw [C.jet_succ_of_y_eq_one hy (C.c (C.centre p₀))] at hh
  exact hh

theorem full_contact_at (hκ : 0 < κ)
    (h : ProductGap m K x u c) (p : C.places) (i : Fin m) (n : ℕ)
    (hn : (n:ℚ) < u i*x i * C.mu (productJetWeight κ x u) p) :
    PowerSeries.coeff n (C.translatedSeries (C.c (C.centre p₀)) p i -
      PowerSeries.C (C.shiftedCentre p₀ p i) - branchLog (C.seriesY p)) = 0 := by
  have hh := C.jet_coeff_zero _ (productJetWeight_pos hκ h) p i.succ n
    (by simpa [productJetWeight,mul_comm] using hn)
  rw [← C.jet_eq_translated (C.c (C.centre p₀)) p] at hh
  exact hh

theorem extra_contact_at (hκ : 0 < κ)
    (h : ProductGap m K x u c) (p : C.places) (n : ℕ)
    (hn : (n:ℚ) < basesExtraWeight u x κ (coordinateSupport (C.productX p₀)) *
      C.mu (productJetWeight κ x u) p) :
    PowerSeries.coeff n (branchLog (C.seriesY p)) = 0 := by
  refine branchLog_extra _ _ _ _ _ (C.shiftedCentre p₀ p)
    (C.translatedSeries (C.c (C.centre p₀)) p) _ (C.constantCoeff_seriesY p) ?_ ?_
    (C.full_contact_at p₀ hκ h p) n hn
  · intro j hj
    exact C.jet_coeff_zero _ (productJetWeight_pos hκ h) p 0 j
      (by simpa [productJetWeight,mul_comm] using hj)
  · intro i hi
    have hx : C.productX p₀ i = 0 := by simpa [mem_coordinateSupport] using hi
    have e : C.translatedX (C.c (C.centre p₀)) i = 0 := Subtype.ext hx
    unfold translatedSeries
    rw [e,map_zero]

#print axioms extra_contact_at
end MarksCurve
end
end PiClose
