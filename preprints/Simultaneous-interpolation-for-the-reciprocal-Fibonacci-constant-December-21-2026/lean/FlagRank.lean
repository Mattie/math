module

public import Flags
public import ThinLocalDegree

@[expose] public section

/- Exact rank at the concrete Fibonacci moduli, including both truncated
jets, all eight lists and the whole sample progression. -/
set_option autoImplicit false
noncomputable section
open FibonacciPrimary FibonacciSpacing Finset Polynomial Thin Function
namespace FibFrame.Gates
open Packed
variable {n J : ℕ} {u v : ℤ}

def finiteRows (n : ℕ) (u v : ℤ) (A : GoldenField[X] × GoldenField[X]) :=
  ∀ i : Label n, finiteG i ∣ Thin.contract A (finiteB u v i).1 (finiteB u v i).2

theorem retained_dvd {A : GoldenField[X] × GoldenField[X]} (hv : v ≠ 0)
    (ha : finiteRows n u v A) {i : Label n} (hi : i ∈ kept n) :
    finiteG i ∣ rowDet A (transferRow τ T.a T.b T.c T.d A) := by
  rw [mem_kept] at hi
  cases i with
  | inl b =>
    rw [retained] at hi
    exact determinant_step (mem_cells.mp b.property).1 hi.1
      (ha (.inl b)) (ha (.inl ⟨_,hi.2⟩))
  | inr i =>
    rw [retained] at hi
    have ht := ha (.inr ⟨i.val+1,hi⟩)
    simp only [finiteG,finiteB,← Nat.add_assoc] at ht
    exact test_step hv (ha (.inr i)) ht

def retainedDivisor (n : ℕ) := ∏ i ∈ kept n, finiteG i
theorem retained_bound {A : GoldenField[X] × GoldenField[X]} (hv : v ≠ 0)
    (ha : finiteRows n u v A) (J : ℕ) :
    retainedDivisor n ∣ rowDet A (transferRow τ T.a T.b T.c T.d A) ∧
    IsCoprime (retainedDivisor n) (X^J) ∧
    equations n J ≤ (retainedDivisor n).natDegree + 2*J + lost := by
  refine ⟨Finset.prod_dvd_of_coprime ((finite_coprime n).set_pairwise _)
    (fun _ hi => retained_dvd hv ha hi),?_,?_⟩
  · exact IsCoprime.prod_left (fun i _ => (finite_X i).pow_right)
  · rw [eqns_weight,retainedDivisor,natDegree_prod_of_monic _ _ (fun i _ => finite_monic i)]
    simp only [finite_deg]
    have := retained_weight n
    omega

def system (n J : ℕ) (u v : ℤ) (k : ℕ) :=
  localConditions (moduli (n:=n) J) (moduli_monic J)
    (fun i => (directions J u v i).1) (fun i => (directions J u v i).2)
    J (plusJet.trunc J) k

theorem kernel_finite {k : ℕ} (A : LinearMap.ker (system n J u v k)) :
    finiteRows n u v (Thin.forget GoldenField A.val) :=
  fun i => ((localConditions_eq_zero_iff _ _ _ _ _ _ _ _).mp A.property).1 (some i)

set_option maxHeartbeats 500000 in
theorem full_rank {w : ℝ} (hw : 2 < w) (hex : Exceptional sumFib w) (hv : v ≠ 0)
    (N : ℕ) (hN : equations n J + 2*289 + lost ≤ 2*(N+1)) :
    Surjective (system n J u v (N+1)) := by
  let _ : Infinite GoldenField := Infinite.of_injective _ test_inj
  obtain ⟨x,hx⟩ := exists_test_point (moduli (n:=n) J) (fun i => (moduli_monic J i).ne_zero)
  refine localConditions_near_half _ _ _ _ _ 289 lost (minusJet.trunc J) _ x τ τ_ne
    (directions_primitive J u hv) (moduli_coprime n J) hx none rfl rfl rfl
    T.a T.b T.c T.d (T.a + T.b * minusJet.trunc J)
    (reverseT.a + reverseT.b * plusJet.trunc J)
    (degree_a.trans (by decide)) (degree_b.trans (by decide)) (degree_c.trans (by decide))
    degree_d ?_ (minusJet_trunc_residual J) ?_ (plusJet_trunc_residual J)
    (fun _ h => rank_exceptional hw hex h) ?_ N hN
  · rw [sub_self]
    exact dvd_zero _
  · change X^J ∣ (reverseT.a + reverseT.b * plusJet.trunc J) -
      (reverseT.a + reverseT.b * plusJet.trunc J)
    rw [sub_self]
    exact dvd_zero _
  · intro k A _
    exact ⟨retainedDivisor n,retained_bound hv (kernel_finite (n:=n) (J:=J) (u:=u) (v:=v) A) J⟩

def inputDegree (n J : ℕ) := (equations n J + 2*289 + lost) / 2

theorem system_onto {w : ℝ} (hw : 2 < w) (hex : Exceptional sumFib w)
    (n J : ℕ) (u v : ℤ) (hv : v ≠ 0) :
    Surjective (system n J u v (inputDegree n J + 1)) :=
  full_rank hw hex hv _ (by unfold inputDegree;omega)

end FibFrame.Gates
