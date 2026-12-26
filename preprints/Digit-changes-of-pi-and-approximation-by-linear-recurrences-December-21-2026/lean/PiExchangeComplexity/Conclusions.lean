/- Adapted from Mick Darling, PiExchangeComplexity, ebcafabf (Apache-2.0).
State the improved ordinary count. D and F use the revised definitions. -/
import PiExchangeComplexity.Adjacent
import PiExchangeComplexity.Asymptotic
import PiExchangeComplexity.Counting
import PiExchangeComplexity.Corollaries
import PiExchangeComplexity.TupleExclusion
import PiExchangeComplexity.Weyl

/-! Unconditional statements for π. -/
namespace PiExchange
open Real Filter Finset

/-- Theorem C in its consecutive-weight formulation. -/
theorem theoremC (a b : ℕ) (hb : 2 ≤ b) (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (p : Fin (dim a) → ℤ) (q : Fin (dim a) → ℕ)
    (bad : ∀ i, Exceptional a b δ (p i) (q i))
    (first : (D a:ℝ) < weight (q ⟨0,dim_pos a⟩))
    (step : ∀ j i : Fin (dim a), j.val+1 = i.val → (D a:ℝ)*weight (q j) < weight (q i)) :
    False :=
  tupleExclusion a b hb δ hδ hδ' p q bad (chainOfAdjacent a q first step)

theorem piOrdinaryFinite (a : ℕ) : {x | Ordinary a x}.Finite :=
  ordinaryFinite tupleExclusion a

theorem piOrdinaryCount (a : ℕ) :
    ({x | Ordinary a x}.ncard : ℝ) ≤
      ((18 + 964*409600)*12^2) * (H a:ℝ)^3 * (log (2*H a))^2 :=
  ordinaryLogBound tupleExclusion a

theorem piMarkingBound (a b : ℕ) (hb : 2 ≤ b) (δ : ℝ) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (s : Finset ℕ) (hs : ∀ j ∈ s, Marked a b δ j) : s.card ≤ dim a * ell a :=
  markingBound tupleExclusion a b hb δ hd hd' s hs

theorem theoremDFinite (a b N : ℕ) (hb : 2 ≤ b) (_ha : 32 ≤ H a) (hN : 1 ≤ N) :
    H a / 9 * (Nat.log 2 N - dim a * ell a) ≤ changes b N :=
  finiteChanges tupleExclusion a b N hb _ha hN

theorem theoremD :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, 2 ≤ b →
      c*F N ≤ changes b N :=
  digit_lower tupleExclusion

theorem piOtherDigits :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, 2 ≤ b →
      ∀ d, c*F N ≤ different b N d :=
  other_digits tupleExclusion

theorem piNonzeroDigits :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, 2 ≤ b →
      c*F N ≤ ((range N).filter fun n => digit b n ≠ 0).card :=
  nonzero_digits tupleExclusion

theorem piBinaryDigits :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, d < 2 →
      c*F N ≤ ((range N).filter fun n => digit 2 n = d).card :=
  binary_digits tupleExclusion

theorem piTemplateFinite (a b k N : ℕ) (hb : 2 ≤ b) (hk : 2 ≤ k)
    (ha : 1024*k ≤ H a) (hN : 1 ≤ N) (v : ℕ → ℕ) (hv : TwoTemplates k v) :
    H a / (192*k) * (Nat.log 2 N - (72*k+3)*(dim a*ell a)) ≤ hamming b N v :=
  templateFinite tupleExclusion a b k N hb hk ha hN v hv

theorem piTemplates (k : ℕ) (hk : 2 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, 2 ≤ b →
      c*F N ≤ templateDistance b k N :=
  templateSaving tupleExclusion k hk

theorem piWeyl (m : ℤ) (b : ℕ) (hb : 2 ≤ b) (hm : m ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c*F N ≤ (N:ℝ) - ‖weyl m b N‖ :=
  weylSaving tupleExclusion m b hb hm

end PiExchange
