import BasesVolume
import OAI.NumberTheory.PiExponent.Polynomials.AuxiliaryPolynomial

namespace PiClose

open scoped BigOperators Topology
open Filter OAI.PiExponent

noncomputable section

def basesDegree {d : ℕ} (W : Fin d → ℚ) (a : Fin d →₀ ℕ) : ℝ :=
  ∑ i, (W i : ℝ) * (a i : ℝ)

abbrev BasesJetIndex {d : ℕ} (J : Type*) (V : Fin d → ℚ) (β : ℚ) (N : ℝ) :=
  J × ↥(strictWeightedSimplex (fun i => (V i : ℝ)) ((β : ℝ) * N))

/-- Arbitrary arity and arbitrary image-centre index with the prescribed cardinality bound. -/
theorem bases_eventually_auxiliary {d : ℕ} {J : Type*} [Fintype J]
    (W V : Fin d → ℚ) (hW : ∀ i, 0 < W i) (hV : ∀ i, 0 < V i)
    (C : ℕ) (hJ : Fintype.card J ≤ C) (β : ℚ) (hβ : 0 < β)
    (hvol : (C : ℚ) * β ^ d * (∏ i, W i) < ∏ i, V i) :
    ∀ᶠ N : ℝ in atTop,
      ∀ A : MvPolynomial (Fin d) ℂ →ₗ[ℂ] (BasesJetIndex J V β N → ℂ),
      ∃ p : MvPolynomial (Fin d) ℂ, p ≠ 0 ∧
        (∀ a ∈ p.support, basesDegree W a ≤ N) ∧ A p = 0 := by
  classical
  have hVprod : 0 < ∏ i, (V i : ℝ) := Finset.prod_pos (fun i _ => by exact_mod_cast hV i)
  have hvol' : (C : ℝ) * (β : ℝ) ^ d * (∏ i, (W i : ℝ)) / (∏ i, (V i : ℝ)) < 1 :=
    (div_lt_one hVprod).mpr (by exact_mod_cast hvol)
  filter_upwards [eventually_auxiliary_card_lt W V hW hV C (by exact_mod_cast hβ) hvol'] with N hN
  intro A
  let S := realWeightedSimplex (fun i => (W i : ℝ)) N
  let L := A.comp (polynomialOfCoefficients S)
  have hcard : Fintype.card (BasesJetIndex J V β N) < Fintype.card S := by
    simp only [BasesJetIndex, Fintype.card_prod, Fintype.card_coe]
    exact (Nat.mul_le_mul_right _ hJ).trans_lt hN
  obtain ⟨y, hy, hLy⟩ := exists_nonzero_kernel_of_card_lt L hcard
  refine ⟨polynomialOfCoefficients S y, ?_, ?_, hLy⟩
  · intro hz
    apply hy
    apply polynomialOfCoefficients_injective S
    simpa using hz
  · intro a ha
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (polynomialOfCoefficients_support S y ha)
    simpa only [basesDegree, InterpolationMatrix.exponentVector_apply] using
      (mem_realWeightedSimplex (fun i => by exact_mod_cast hW i)).mp hz

/-- Version with one formal power series evaluation map at each image centre. -/
theorem bases_eventually_formal_auxiliary {d : ℕ} {J : Type*} [Fintype J]
    (W V : Fin d → ℚ) (hW : ∀ i, 0 < W i) (hV : ∀ i, 0 < V i)
    (C : ℕ) (hJ : Fintype.card J ≤ C) (β : ℚ) (hβ : 0 < β)
    (hvol : (C : ℚ) * β ^ d * (∏ i, W i) < ∏ i, V i) :
    ∀ᶠ N : ℝ in atTop,
      ∀ A : J → (MvPolynomial (Fin d) ℂ →ₗ[ℂ] MvPowerSeries (Fin d) ℂ),
      ∃ p : MvPolynomial (Fin d) ℂ, p ≠ 0 ∧
        (∀ a ∈ p.support, basesDegree W a ≤ N) ∧
        ∀ j a, basesDegree V a < (β : ℝ) * N → MvPowerSeries.coeff a (A j p) = 0 := by
  filter_upwards [bases_eventually_auxiliary W V hW hV C hJ β hβ hvol] with N hN
  intro A
  let L : MvPolynomial (Fin d) ℂ →ₗ[ℂ] (BasesJetIndex J V β N → ℂ) :=
    LinearMap.pi (fun u => (MvPowerSeries.coeff (InterpolationMatrix.exponentVector u.2.1)).comp
      (A u.1))
  obtain ⟨p, hp, hdeg, hLp⟩ := hN L
  refine ⟨p, hp, hdeg, ?_⟩
  intro j a ha
  have hv : (fun i => a i) ∈ strictWeightedSimplex (fun i => (V i : ℝ)) ((β : ℝ) * N) :=
    (mem_strictWeightedSimplex (fun i => by exact_mod_cast hV i)).mpr ha
  have he : InterpolationMatrix.exponentVector (fun i => a i) = a := by ext i; simp
  have hh := congrFun hLp (j, ⟨_, hv⟩)
  simpa only [L, LinearMap.pi_apply, LinearMap.comp_apply, Pi.zero_apply, he] using hh

def basesIndex {m d : ℕ} (B : Finset (Fin m)) (h : B.card = d) : Fin d ≃ ↥B :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe B).trans h)).symm

theorem basesIndex_prod {m d : ℕ} (B : Finset (Fin m)) (e : Fin d ≃ ↥B)
    (f : Fin m → ℚ) : (∏ i, f (e i)) = ∏ i ∈ B, f i := by
  rw [Equiv.prod_comp e (fun i => f i.val), Finset.prod_coe_sort]

variable {m K d : ℕ} {x u : Fin m → ℚ} {c w κ β : ℚ}
variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
variable {v : Fin m → V} {I B E : Finset (Fin m)}

theorem bases_ordinary_auxiliary {J : Type*} [Fintype J]
    (h : ProductGap m K x u c) (hβ : BasesOrdinaryBeta m K u c β)
    (hb : IsGreedyBasis (K := 𝕜) v Finset.univ B)
    (he : IsDescendingGreedyBasis (𝕜 := 𝕜) v Finset.univ E)
    (hv : ∀ i, v i ≠ 0)
    (b : Fin d ≃ ↥B) (e : Fin d ≃ ↥E) (hJ : Fintype.card J ≤ d * K) :
    let W : Fin d → ℚ := fun j => x (b j)
    let V' : Fin d → ℚ := fun j => u (e j) * x (e j)
    ∀ᶠ N : ℝ in atTop,
      ∀ A : J → (MvPolynomial (Fin d) ℂ →ₗ[ℂ] MvPowerSeries (Fin d) ℂ),
      ∃ p : MvPolynomial (Fin d) ℂ, p ≠ 0 ∧
        (∀ a ∈ p.support, basesDegree W a ≤ N) ∧
        ∀ j a, basesDegree V' a < (β : ℝ) * N → MvPowerSeries.coeff a (A j p) = 0 := by
  dsimp only
  have hd : d = B.card := by simpa using Fintype.card_congr b
  have hβpos : 0 < β := (one_div_pos.mpr h.slope_pos).trans hβ.above
  apply bases_eventually_formal_auxiliary _ _ (fun j => h.weight_pos (b j))
    (fun j => mul_pos (bases_u_pos h (e j)) (h.weight_pos (e j))) (d * K) hJ β hβpos
  rw [basesIndex_prod B b x, basesIndex_prod E e (fun i => u i * x i), Nat.cast_mul, hd]
  exact bases_ordinary_volume h hβ hb he hv

theorem bases_full_auxiliary {J : Type*} [Fintype J]
    (h : ProductGap m K x u c) (hf : ProductFullVolume m K x u w κ c)
    (hβ : BasesFullBeta m K u w κ c β)
    (hb : IsGreedyBasis (K := 𝕜) v I B)
    (he : IsDescendingGreedyBasis (𝕜 := 𝕜) v I E)
    (hv : ∀ i ∈ I, v i ≠ 0)
    (b : Fin d ≃ ↥B) (e : Fin d ≃ ↥E) (hJ : Fintype.card J ≤ (d + 1) * K) :
    let W : Fin (d + 1) → ℚ := Fin.cons (((d + 1 : ℕ) : ℚ) * w) (fun j => x (b j))
    let V' : Fin (d + 1) → ℚ := Fin.cons (basesExtraWeight u x κ I) (fun j => u (e j) * x (e j))
    ∀ᶠ N : ℝ in atTop,
      ∀ A : J → (MvPolynomial (Fin (d + 1)) ℂ →ₗ[ℂ] MvPowerSeries (Fin (d + 1)) ℂ),
      ∃ p : MvPolynomial (Fin (d + 1)) ℂ, p ≠ 0 ∧
        (∀ a ∈ p.support, basesDegree W a ≤ N) ∧
        ∀ j a, basesDegree V' a < (β : ℝ) * N → MvPowerSeries.coeff a (A j p) = 0 := by
  dsimp only
  have hd : d = B.card := by simpa using Fintype.card_congr b
  have hβpos : 0 < β := (one_div_pos.mpr h.slope_pos).trans hβ.above
  have hW (j : Fin (d + 1)) :
      0 < (Fin.cons (((d + 1 : ℕ) : ℚ) * w) (fun j => x (b j)) : Fin (d + 1) → ℚ) j := by
    cases j using Fin.cases with
    | zero => exact mul_pos (by positivity) hf.w_pos
    | succ j => exact h.weight_pos (b j)
  have hV (j : Fin (d + 1)) :
      0 < (Fin.cons (basesExtraWeight u x κ I) (fun j => u (e j) * x (e j)) :
        Fin (d + 1) → ℚ) j := by
    cases j using Fin.cases with
    | zero => exact basesExtraWeight_pos h hf I
    | succ j => exact mul_pos (bases_u_pos h (e j)) (h.weight_pos (e j))
  apply bases_eventually_formal_auxiliary _ _ hW hV ((d + 1) * K) hJ β hβpos
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [basesIndex_prod B b x, basesIndex_prod E e (fun i => u i * x i), Nat.cast_mul, hd]
  exact bases_full_volume h hf hβ hb he hv

#print axioms bases_choose_full_beta
#print axioms bases_ordinary_auxiliary
#print axioms bases_full_auxiliary

end

end PiClose
