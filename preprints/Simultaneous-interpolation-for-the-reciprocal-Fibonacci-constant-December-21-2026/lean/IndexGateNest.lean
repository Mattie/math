module

public import GateVanishing
public import IndexPoly

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass
namespace FibFrame.Gates
open Packed FibonacciSpacing

variable {R : Type*} [CommRing R]

def indexRow (A : R × R) (M : Block R) : R × R :=
  (A.1 * M.a + A.2 * M.c, A.1 * M.b + A.2 * M.d)

theorem indexRow_mul (A : R × R) (M N : Block R) :
    indexRow A (M.mul N) = indexRow (indexRow A M) N := by
  apply Prod.ext <;> simp only [indexRow,Block.mul] <;> ring

theorem indexRow_map {S : Type*} [CommRing S] (f : R →+* S)
    (A : R × R) (M : Block R) :
    Prod.map f f (indexRow A M) = indexRow (Prod.map f f A) (M.map f) := by
  simp [indexRow,Block.map]

theorem indexRow_choice (A : R × R) (M : Block R) (j : ℕ) :
    A.1 * (chooseColumn M j).1 + A.2 * (chooseColumn M j).2 =
      (indexRow A M).1 + (j:R) * (indexRow A M).2 := by
  simp only [chooseColumn,indexRow]
  ring

theorem indexU_tail (pos : Bool) {h H : ℕ} (hle : h ≤ H) :
    ∃ N, U pos H = (U pos h).mul N := by
  induction H, hle using Nat.le_induction with
  | base => exact ⟨Block.eye, (Block.mul_eye _).symm⟩
  | succ n hn ih =>
    obtain ⟨N,hN⟩ := ih
    exact ⟨N.mul (hop pos n),by rw [U_step,hN,Block.mul_assoc]⟩

theorem indexRow_vanish_of_output {m : Mode} {r : ℕ} {A : O[X] × O[X]}
    (hr : allowed m r)
    (hA : poly m r ∣ A.1 * (integralColumn m r).1 + A.2 * (integralColumn m r).2) :
    poly m r ∣ (indexRow A (integralPath m r)).1 ∧
      poly m r ∣ (indexRow A (integralPath m r)).2 := by
  have h := map_dvd inclPoly hA
  rw [map_add,map_mul,map_mul] at h
  change G m r ∣ _ at h
  have H : G m r ∣ contract (Prod.map inclPoly inclPoly A) (column m r).1 (column m r).2 := by
    rw [column_eq]
    exact h
  constructor
  · simpa [indexRow,Block.act] using integral_vanish hr H (1,0)
  · simpa [indexRow,Block.act] using integral_vanish hr H (0,1)

theorem indexRow_earlier {m : Mode} {r H : ℕ} {A : O[X] × O[X]}
    (hr : allowed m r) (hH : height m r ≤ H)
    (hA : poly m r ∣ A.1 * (integralColumn m r).1 + A.2 * (integralColumn m r).2) :
    poly m r ∣ (indexRow A (U m.positive H)).1 ∧
      poly m r ∣ (indexRow A (U m.positive H)).2 := by
  obtain ⟨N,hN⟩ := indexU_tail m.positive hH
  change U m.positive H = (integralPath m r).mul N at hN
  rw [hN,indexRow_mul]
  obtain ⟨h₁,h₂⟩ := indexRow_vanish_of_output hr hA
  exact ⟨dvd_add (h₁.mul_right N.a) (h₂.mul_right N.c),
    dvd_add (h₁.mul_right N.b) (h₂.mul_right N.d)⟩

theorem indexRow_product {A : O[X] × O[X]} (pos : Bool) (H : ℕ)
    (s : Finset (Mode × ℕ))
    (hr : ∀ i ∈ s, allowed i.1 i.2)
    (hp : ∀ i ∈ s, i.1.positive = pos)
    (hH : ∀ i ∈ s, height i.1 i.2 ≤ H)
    (hA : ∀ i ∈ s, poly i.1 i.2 ∣
      A.1 * (integralColumn i.1 i.2).1 + A.2 * (integralColumn i.1 i.2).2) :
    (∏ i ∈ s, poly i.1 i.2) ∣ (indexRow A (U pos H)).1 ∧
    (∏ i ∈ s, poly i.1 i.2) ∣ (indexRow A (U pos H)).2 := by
  have hc (i : Mode × ℕ) (hi : i ∈ s) (j : Mode × ℕ) (hj : j ∈ s) (hne : i ≠ j) :
      IsCoprime (G i.1 i.2) (G j.1 j.2) :=
    gate_coprime (hr i hi) (hr j hj) (by
      by_contra! h
      exact hne (Prod.ext h.1 h.2))
  have hd i hi := hp i hi ▸ indexRow_earlier (hr i hi) (hH i hi) (hA i hi)
  exact ⟨monic_prod_dvd goldenOrderIncl incl_injective s _ _ (fun i _ => monic i.1 i.2)
      hc (fun i hi => (hd i hi).1),
    monic_prod_dvd goldenOrderIncl incl_injective s _ _ (fun i _ => monic i.1 i.2)
      hc (fun i hi => (hd i hi).2)⟩

end FibFrame.Gates
