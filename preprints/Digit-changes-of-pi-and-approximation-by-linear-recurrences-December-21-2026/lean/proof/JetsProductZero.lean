import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace PiClose

open scoped BigOperators

variable {𝕜 J : Type*} [Field 𝕜]

/-- A finite sum of separated Taylor coefficients on a product. -/
def separatedCoeff {n : ℕ} {I : Type*} [Fintype I]
    (a : I → 𝕜) (f : I → Fin n → J → 𝕜) (t : Fin n → J) : 𝕜 :=
  ∑ i, a i * ∏ k, f i k (t k)

/-- The product zero estimate for any space of Taylor coefficient arrays equipped
with nested pole bounds and a one-factor zero estimate. Budgets use integer units
after clearing the denominators of the finitely many pole bounds. -/
theorem product_zero_of_one_factor
    (V : ℕ → Submodule 𝕜 (J → 𝕜)) (hV : Monotone V)
    (cost : J → ℚ) (ρ : ℚ) (hρ : 0 ≤ ρ)
    (hone : ∀ (d : ℕ) (g : J → 𝕜), g ∈ V d → g ≠ 0 →
      ∃ t : J, g t ≠ 0 ∧ cost t ≤ d * ρ)
    {I : Type*} [Fintype I] (n N : ℕ)
    (a : I → 𝕜) (b : I → Fin n → ℕ) (f : I → Fin n → J → 𝕜)
    (hb : ∀ i, ∑ k, b i k ≤ N) (hf : ∀ i k, f i k ∈ V (b i k))
    (hne : ∃ t, separatedCoeff a f t ≠ 0) :
    ∃ t, separatedCoeff a f t ≠ 0 ∧ ∑ k, cost (t k) ≤ N * ρ := by
  classical
  induction n generalizing I N with
  | zero =>
    obtain ⟨t, ht⟩ := hne
    exact ⟨t, ht, by simpa using mul_nonneg (Nat.cast_nonneg N) hρ⟩
  | succ n ih =>
    let slice (t : Fin n → J) : J → 𝕜 :=
      ∑ i, (a i * ∏ k : Fin n, f i k.succ (t k)) • f i 0
    have hslice (t : Fin n → J) (s : J) :
        slice t s = separatedCoeff a f (Fin.cons s t) := by
      simp only [slice, separatedCoeff, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      exact Finset.sum_congr rfl fun i _ => by ring
    obtain ⟨t, ht⟩ := hne
    have ht' : slice (Fin.tail t) (t 0) ≠ 0 := by
      rwa [hslice, Fin.cons_self_tail]
    let P (d : ℕ) : Prop := ∀ t, slice t ∈ V d
    have hN : P N := by
      intro t
      apply Submodule.sum_mem
      intro i _
      apply Submodule.smul_mem
      apply hV _ (hf i 0)
      exact (Finset.single_le_sum (fun j _ => Nat.zero_le (b i j)) (Finset.mem_univ 0)).trans (hb i)
    have hP : ∃ d, P d := ⟨N, hN⟩
    let d := Nat.find hP
    have hd : P d := Nat.find_spec hP
    have hdN : d ≤ N := Nat.find_min' hP hN
    obtain ⟨L, hL, hLow⟩ :
        ∃ L : (J → 𝕜) →ₗ[𝕜] 𝕜, (∃ t, L (slice t) ≠ 0) ∧
          ∀ i, b i 0 < d → L (f i 0) = 0 := by
      by_cases hd0 : d = 0
      · exact ⟨LinearMap.proj (t 0), ⟨_, ht'⟩, fun i hi => by omega⟩
      have hfail : ¬ P (d - 1) := Nat.find_min hP (by omega)
      obtain ⟨s, hs⟩ := not_forall.mp hfail
      obtain ⟨L, hLs, hker⟩ := Submodule.exists_le_ker_of_notMem hs
      refine ⟨L, ⟨s, hLs⟩, fun i hi => hker ?_⟩
      exact hV (show b i 0 ≤ d - 1 by omega) (hf i 0)
    let I' := {i : I // d ≤ b i 0}
    let a' (i : I') := a i.1 * L (f i.1 0)
    let b' (i : I') (k : Fin n) := b i.1 k.succ
    let f' (i : I') (k : Fin n) := f i.1 k.succ
    have htail (s : Fin n → J) : separatedCoeff a' f' s = L (slice s) := by
      simp only [separatedCoeff, a', f', slice, map_sum, map_smul, smul_eq_mul]
      let g (i : I) := (a i * ∏ k : Fin n, f i k.succ (s k)) * L (f i 0)
      calc
        _ = ∑ i : I', g i := Finset.sum_congr rfl (fun i _ => by unfold g; ring)
        _ = ∑ i ∈ Finset.univ.filter (fun i => d ≤ b i 0), g i := by
          symm
          exact Finset.sum_subtype _ (by simp) _
        _ = ∑ i, g i := by
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro i _ hi
          have hlt : b i 0 < d := by simpa using hi
          simp [g, hLow i hlt]
    have hb' (i : I') : ∑ k, b' i k ≤ N - d := by
      have hi := hb i.1
      rw [Fin.sum_univ_succ] at hi
      exact Nat.le_sub_of_add_le (by
        calc (∑ k, b' i k) + d ≤ (∑ k, b' i k) + b i.1 0 :=
              Nat.add_le_add_left i.2 _
             _ ≤ N := by simpa [b', add_comm] using hi)
    obtain ⟨s, hs, hcost⟩ := ih (N - d) a' b' f' hb' (fun i k => hf i.1 k.succ)
      (by simpa only [htail] using hL)
    have hs' : slice s ≠ 0 := by
      intro heq
      simp [htail, heq] at hs
    obtain ⟨r, hr, hrcost⟩ := hone d (slice s) (hd s) hs'
    refine ⟨Fin.cons r s, (hslice s r).symm ▸ hr, ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [Nat.cast_sub hdN] at hcost
    linarith

end PiClose
