module

public import DualOne

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Finset Filter Topology Function FibonacciPrimary FibonacciSort
open FibonacciSpacing.Numeric

theorem bool_partition {α : Type} (F : Finset α) (G : α → Bool) (f : α → ℝ) :
    (∑ i ∈ F.filter (fun i => G i=true), f i)+(∑ i ∈ F.filter (fun i => G i=false),f i) =
      ∑ i ∈ F,f i := by
  rw [sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases h : G i <;> simp

def dualBand {n : ℕ} (G : RootIndex n → Bool) (b : Bool) : Finset (RootIndex n) :=
  (band n true).filter fun i => G i = b

def dualMin {n : ℕ} (G : RootIndex n → Bool) (b : Bool) : ℝ :=
  ∑ i ∈ dualBand G b, ∑ k ∈ dualBand G b,min (radial i) (radial k)

def dualMoment {n : ℕ} (G : RootIndex n → Bool) (b : Bool) : ℝ :=
  ∑ i ∈ dualBand G b,radial i

set_option maxHeartbeats 900000

theorem dual_compress {n : ℕ} (G : RootIndex n → Bool)
    {t : RootIndex n → ℕ} {Q : Fin (gridCount n) → Bool}
    {a : Fin (gridCount n) → ℕ}
    (hCap : (band n true).card+gridCount n ≤ jetLength n)
    (ht : ∀ i ∈ band n true, t i ≤ jetLength n)
    (htD : ∀ i ∈ band n true, ∀ k ∈ band n true, G i = G k → t i < jetLength n → t i=t k → i=k)
    (ha : ∀ i, a i ≤ jetLength n)
    (haD : ∀ i k, Q i=Q k → a i < jetLength n → a i=a k → i=k)
    (hCross : ∀ i ∈ band n true, ∀ k, Q k=G i → t i < jetLength n → t i ≠ a k) :
    ∃ A' : Fin (gridCount n) → ℕ,
      (∀ i, A' i ≤ gridCount n) ∧
      (∀ i k, Q i=Q k → A' i < gridCount n → A' i=A' k → i=k) ∧
      (∑ k, rawSampleScore n k (Q k) (a k)) -
        (∑ i ∈ band n true, (t i:ℝ)*radial i) +
        (dualMin G true+dualMin G false)/2 + (gridCount n:ℝ)*dualMoment G false ≤
      (∑ k, rawSampleScore n k (Q k) (A' k)) -
        (typeCount Q:ℝ)*(dualMoment G true-dualMoment G false) +
        (∑ i ∈ band n true,radial i)/2 := by
  classical
  have hex (b : Bool) :=
    dual_compress_one (dualBand G b) (filter_subset _ _) b hCap
      (fun i hi => ht i (mem_filter.mp hi).1)
      (fun i hi k hk => htD i (mem_filter.mp hi).1 k (mem_filter.mp hk).1
        ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm))
      ha haD
      (fun i hi k hk => hCross i (mem_filter.mp hi).1 k (hk.trans (mem_filter.mp hi).2.symm))
  choose A hA hAd hB using hex
  let A' (i : Fin (gridCount n)) := A (Q i) i
  refine ⟨A',fun i => hA (Q i) i,?_,?_⟩
  · intro i k he ht heq
    apply hAd (Q i) i k he ht
    simpa only [A',← he] using heq
  let S (b : Bool) := univ.filter fun k => Q k=b
  have hsum (b : Bool) :
      (∑ k ∈ S b,rawSampleScore n k (Q k) (a k)) -
        (∑ i ∈ dualBand G b,(t i:ℝ)*radial i) + dualMin G b/2 ≤
      (∑ k ∈ S b,rawSampleScore n k (Q k) (A' k)) -
        ((S b).card:ℝ)*dualMoment G b + dualMoment G b/2 := by
    have h (k : Fin (gridCount n)) (hk : k ∈ S b) :
        rawSampleScore n k (Q k) (A' k) = rawSampleScore n k (Q k) (A b k) := by
      simp only [A',(mem_filter.mp hk).2]
    rw [sum_congr rfl h]
    exact hB b
  have hs : (∑ k ∈ S true,rawSampleScore n k (Q k) (a k)) +
      (∑ k ∈ S false,rawSampleScore n k (Q k) (a k)) =
      ∑ k,rawSampleScore n k (Q k) (a k) := bool_partition univ Q _
  have hs' : (∑ k ∈ S true,rawSampleScore n k (Q k) (A' k)) +
      (∑ k ∈ S false,rawSampleScore n k (Q k) (A' k)) =
      ∑ k,rawSampleScore n k (Q k) (A' k) := bool_partition univ Q _
  have hc : ((S true).card:ℝ)+(S false).card = gridCount n := by
    simpa only [S,sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin] using
      bool_partition univ Q (fun _ => 1)
  have hg : dualMoment G true+dualMoment G false = ∑ i ∈ band n true,radial i :=
    bool_partition _ G _
  have ht' : (∑ i ∈ dualBand G true,(t i:ℝ)*radial i) +
      (∑ i ∈ dualBand G false,(t i:ℝ)*radial i) =
      ∑ i ∈ band n true,(t i:ℝ)*radial i := bool_partition _ G _
  rw [show typeCount Q = (S true).card from rfl,←hc]
  linarith only [hs,hs',hg,ht',hsum true,hsum false]

end FibFrame.Gates
