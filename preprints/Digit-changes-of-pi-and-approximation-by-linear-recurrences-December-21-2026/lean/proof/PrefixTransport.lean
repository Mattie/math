import MixedMajorization
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Pi

/-! The majorization step producing the common transport in the mixed-exponent proof. -/

open Finset

namespace PiMixedExponents

private noncomputable def extend {n : ℕ} (x : Fin n → ℝ) (i : ℕ) : ℝ :=
  if hi : i < n then x ⟨i, hi⟩ else 0

private theorem sum_extend {n : ℕ} (x : Fin n → ℝ) :
    ∑ i ∈ range n, extend x i = ∑ i, x i := by
  classical
  refine sum_bij (fun i hi => (⟨i, mem_range.1 hi⟩ : Fin n))
    (fun _ _ => mem_univ _) (fun i j _ _ h => congrArg Fin.val h)
    (fun j _ => ⟨j.val, mem_range.2 j.isLt, rfl⟩) ?_
  intro i hi
  simp [extend, mem_range.1 hi]

private theorem weighted_prefix {n : ℕ} {b h w : Fin n → ℝ}
    (hp : ∀ k ≤ n, ∑ i ∈ range k, extend b i ≤ ∑ i ∈ range k, extend h i)
    (heq : ∑ i, b i = ∑ i, h i) (hw : Antitone w) :
    ∑ i, w i * b i ≤ ∑ i, w i * h i := by
  let C := ∑ j, |w j|
  let v : Fin n → ℝ := fun i => w i + C
  have hv (i : Fin n) : 0 ≤ v i := by
    have hC : |w i| ≤ C := single_le_sum (fun j _ => abs_nonneg (w j)) (mem_univ i)
    dsimp [v]
    linarith [neg_abs_le (w i)]
  have h₀ : 0 ≤ extend v := by
    intro i
    by_cases hi : i < n <;> simp [extend, hi, hv]
  have hanti : AntitoneOn (extend v) (Set.Iio n) := by
    intro i hi j hj hij
    simpa [extend, Set.mem_Iio.1 hi, Set.mem_Iio.1 hj, v] using
      hw (show (⟨i, Set.mem_Iio.1 hi⟩ : Fin n) ≤ ⟨j, Set.mem_Iio.1 hj⟩ from hij)
  have hs (x : Fin n → ℝ) :
      ∑ i ∈ range n, extend x i * extend v i = ∑ i, x i * v i := by
    rw [← sum_extend (fun j => x j * v j)]
    exact sum_congr rfl fun i hi => by simp [extend, mem_range.1 hi]
  have hc := Finset.sum_mul_le_sum_mul_of_sum_range_le hp h₀ hanti
  rw [hs, hs] at hc
  simp only [v, mul_add, sum_add_distrib, ← sum_mul, heq] at hc
  simpa only [mul_comm] using (le_of_add_le_add_right hc)

private theorem permuted_vector_hull {n : ℕ} {b h : Fin n → ℝ}
    (hb : Antitone b)
    (hp : ∀ k ≤ n, ∑ i ∈ range k, extend b i ≤ ∑ i ∈ range k, extend h i)
    (heq : ∑ i, b i = ∑ i, h i) :
    b ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) => h ∘ σ) := by
  classical
  let orbit := Set.range fun σ : Equiv.Perm (Fin n) => h ∘ σ
  change b ∈ convexHull ℝ orbit
  by_contra hn
  have hf : orbit.Finite := Set.finite_range _
  obtain ⟨f, u, hu, hbu⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ orbit) (hf.isClosed_convexHull ℝ) hn
  let w : Fin n → ℝ := fun i => f (Pi.single i 1)
  have expand (x : Fin n → ℝ) : f x = ∑ i, w i * x i := by
    have hx : (∑ i, x i • (Pi.single i (1 : ℝ) : Fin n → ℝ)) = x := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [← hx]
    simp [map_sum, w, mul_comm]
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun i => -w i)
  have hs : Antitone (w ∘ σ) := by
    intro i j hij
    exact neg_le_neg_iff.1 (Tuple.monotone_sort (fun i => -w i) hij)
  have hshift (x : Fin n → ℝ) :
      ∑ i, w i * x i = ∑ i, w (σ i) * x (σ i) :=
    (Equiv.sum_comp σ (fun i => w i * x i)).symm
  have hc : f b ≤ f (h ∘ σ.symm) := by
    rw [expand, expand, hshift b, hshift (h ∘ σ.symm)]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    exact ((hs.monovary hb).sum_mul_comp_perm_le_sum_mul (σ := σ)).trans
      (weighted_prefix hp heq hs)
  have hmem : h ∘ σ.symm ∈ convexHull ℝ orbit :=
    subset_convexHull ℝ orbit ⟨σ.symm, rfl⟩
  exact (not_lt_of_ge hc) ((hu _ hmem).trans hbu)

/-- Decreasing prefix domination and equal total mass give a doubly stochastic
transport realizing the smaller vector. -/
theorem transport_of_prefix {n : ℕ} {b h : Fin n → ℝ} (hb : Antitone b)
    (hp : ∀ k ≤ n, ∑ i ∈ range k, (if hi : i < n then b ⟨i, hi⟩ else 0) ≤
      ∑ i ∈ range k, (if hi : i < n then h ⟨i, hi⟩ else 0))
    (heq : ∑ i, b i = ∑ i, h i) :
    ∃ P : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ P i j) ∧
      (∀ i, ∑ j, P i j = 1) ∧ (∀ j, ∑ i, P i j = 1) ∧ transport P h = b := by
  classical
  obtain ⟨ι, _, w, v, hw, hw1, hv, hsum⟩ :=
    mem_convexHull_iff_exists_fintype.1 (permuted_vector_hull hb hp heq)
  choose σ hσ using hv
  let P (i j : Fin n) := ∑ a, if σ a i = j then w a else 0
  refine ⟨P, fun i j => sum_nonneg (fun a _ => by split_ifs <;> simp [hw]), ?_, ?_, ?_⟩
  · intro i
    unfold P
    rw [sum_comm]
    simpa using hw1
  · intro j
    unfold P
    rw [sum_comm]
    have he (a : ι) (i : Fin n) : σ a i = j ↔ i = (σ a).symm j :=
      ((σ a).eq_symm_apply).symm
    simpa only [he, sum_ite_eq', mem_univ, ite_true] using hw1
  · ext i
    unfold transport P
    simp_rw [sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    have hi := congrFun hsum i
    have hvapp (a : ι) : v a i = h (σ a i) := (congrFun (hσ a) i).symm
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hvapp] at hi
    simpa [Function.comp_apply] using hi

/-- The finite model in the paper has a pointwise floor of one. -/
theorem sqrt_model_floor {n : ℕ} (i : Fin n) :
    1 ≤ 2 * Real.sqrt (n : ℝ) * (Real.sqrt ((i.val : ℝ) + 1) - Real.sqrt i.val) := by
  have hin : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  have hi : (i.val : ℝ) ≤ (n : ℝ) := by linarith
  have hupper := add_le_add (Real.sqrt_le_sqrt hin) (Real.sqrt_le_sqrt hi)
  have hdiff : 0 ≤ Real.sqrt ((i.val : ℝ) + 1) - Real.sqrt i.val :=
    sub_nonneg.2 (Real.sqrt_le_sqrt (by linarith))
  have hprod := mul_le_mul_of_nonneg_right hupper hdiff
  have hs1 := Real.sq_sqrt (show 0 ≤ (i.val : ℝ) + 1 by positivity)
  have hs0 := Real.sq_sqrt (show 0 ≤ (i.val : ℝ) by positivity)
  calc
    1 = (Real.sqrt ((i.val : ℝ) + 1) + Real.sqrt i.val) *
        (Real.sqrt ((i.val : ℝ) + 1) - Real.sqrt i.val) := by
      linear_combination hs0 - hs1
    _ ≤ _ := by simpa only [two_mul] using hprod

/-- The maximizing prefix in Section 2 has the common transport used in Section 3. -/
theorem sqrt_model_transport {n : ℕ} {F : ℝ} (hF : 0 < F) {g : ℕ → ℝ}
    (hanti : AntitoneOn g (Set.Iio n))
    (hp : ∀ k ≤ n, ∑ i ∈ range k, g i ≤ F * Real.sqrt k)
    (heq : ∑ i ∈ range n, g i = F * Real.sqrt n) :
    let b : Fin n → ℝ := fun i => (2 * Real.sqrt n / F) * g i.val
    let h : Fin n → ℝ := fun i =>
      (2 * Real.sqrt n) * (Real.sqrt ((i.val : ℝ) + 1) - Real.sqrt i.val)
    ∃ P : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ P i j) ∧
      (∀ i, ∑ j, P i j = 1) ∧ (∀ j, ∑ i, P i j = 1) ∧
      transport P h = b ∧ ∀ i, 1 ≤ b i := by
  let b : Fin n → ℝ := fun i => (2 * Real.sqrt n / F) * g i.val
  let h : Fin n → ℝ := fun i =>
    (2 * Real.sqrt n) * (Real.sqrt ((i.val : ℝ) + 1) - Real.sqrt i.val)
  change ∃ P, _ ∧ _ ∧ _ ∧ transport P h = b ∧ _
  have hex (k : ℕ) (hk : k ≤ n) (x : ℕ → ℝ) :
      ∑ i ∈ range k, extend (fun j : Fin n => x j.val) i = ∑ i ∈ range k, x i :=
    sum_congr rfl fun i hi => by simp [extend, (mem_range.1 hi).trans_le hk]
  have hb : Antitone b := by
    intro i j hij
    exact mul_le_mul_of_nonneg_left
      (hanti (Set.mem_Iio.2 i.isLt) (Set.mem_Iio.2 j.isLt) hij) (by positivity)
  have hprefix (k : ℕ) (hk : k ≤ n) :
      ∑ i ∈ range k, extend b i ≤ ∑ i ∈ range k, extend h i := by
    rw [hex k hk (fun i => 2 * Real.sqrt n / F * g i),
      hex k hk (fun i => 2 * Real.sqrt n * (Real.sqrt ((i : ℝ) + 1) - Real.sqrt i))]
    exact (normalized_prefix hF g hp heq).1 k hk
  have htotal : ∑ i, b i = ∑ i, h i := by
    rw [← sum_extend b, ← sum_extend h,
      hex n le_rfl (fun i => 2 * Real.sqrt n / F * g i),
      hex n le_rfl (fun i => 2 * Real.sqrt n * (Real.sqrt ((i : ℝ) + 1) - Real.sqrt i))]
    rw [(normalized_prefix hF g hp heq).2, sqrt_prefix]
    rw [mul_assoc, ← sq, Real.sq_sqrt (by positivity)]
  obtain ⟨P, hP, hr, hc, hPh⟩ := transport_of_prefix hb hprefix htotal
  refine ⟨P, hP, hr, hc, hPh, fun i => ?_⟩
  have hlow := transport_mono hP (fun j => sqrt_model_floor j) i
  rw [transport_const hr 1, hPh] at hlow
  exact hlow

end PiMixedExponents

#print axioms PiMixedExponents.transport_of_prefix
#print axioms PiMixedExponents.sqrt_model_transport
