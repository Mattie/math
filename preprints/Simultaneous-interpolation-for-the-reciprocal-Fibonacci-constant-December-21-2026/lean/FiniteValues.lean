module

public import CoordinateValues
public import IndexGateIndex
public import Mathlib.Algebra.Polynomial.Eval.Subring

@[expose] public section

set_option autoImplicit false
noncomputable section
open Thin Polynomial Function FibonacciPrimary FibonacciSpacing
namespace FibFrame.Gates
open Packed FibonacciSample
variable {k n J : ℕ}

def sampleOut (i : ℕ) (u v : ℤ) (A : O[X] × O[X]) :=
  A.1.eval (pointO (2*i)) * (orderZ i u v).1 + A.2.eval (pointO (2*i)) * (orderZ i u v).2

theorem gate_field_value (u v : ℤ) (x : Source k → O) (b : (cells n : Type))
    (i : Fin (poly b.val.1 b.val.2).natDegree) :
    (fieldMatrix n J u v k).mulVec (goldenOrderIncl ∘ x) (.inl (.inl ⟨b,i⟩)) =
      goldenOrderIncl ((indexOut b.val (input x) %ₘ indexGate b.val).coeff i) := by
  rw [coordinate_gate,input_map,column_eq,indexGate,← coeff_map,map_modByMonic goldenOrderIncl
    (monic b.val.1 b.val.2)]
  change _ = (inclPoly (indexOut b.val (input x)) %ₘ G b.val.1 b.val.2).coeff _
  rw [indexOut,map_add,map_mul,map_mul]
  rfl

theorem point_incl (i : ℕ) : goldenOrderIncl (pointO (2*i)) = goldenX i := by
  rw [pointO_incl,point_eq_X]

theorem sample_eval (A : O[X]) (i : ℕ) :
    (A.map goldenOrderIncl).eval (goldenX i) = goldenOrderIncl (A.eval (pointO (2*i))) := by
  rw [← point_incl,eval_map,eval₂_at_apply]

theorem sample_field_value (u v : ℤ) (x : Source k → O) (j : Fin (gridCount n)) :
    (fieldMatrix n J u v k).mulVec (goldenOrderIncl ∘ x) (.inl (.inr j)) =
      goldenOrderIncl (sampleOut (gridStart n+j.val) u v (input x)) := by
  rw [coordinate_sample,input_map,← orderZ_incl,sampleOut,map_add,map_mul,map_mul]
  simp only [Prod.map_fst,Prod.map_snd,coe_mapRingHom,sample_eval]

def finiteValue (u v : ℤ) (A : O[X] × O[X]) : FiniteCoord n → O
  | .inl ⟨b,i⟩ => (indexOut b.val A %ₘ indexGate b.val).coeff i
  | .inr j => sampleOut (gridStart n+j.val) u v A

theorem finite_field_value (u v : ℤ) (x : Source k → O) (i : FiniteCoord n) :
    (fieldMatrix n J u v k).mulVec (goldenOrderIncl ∘ x) (.inl i) =
      goldenOrderIncl (finiteValue u v (input x) i) := by
  rcases i with (⟨b,i⟩|j)
  · exact gate_field_value _ _ _ _ _
  · exact sample_field_value _ _ _ _

theorem scale_value {ι : Type} {κ : Type} [Fintype κ] (B : Matrix ι κ GoldenField)
    (c : ℕ) (x : κ → O) (i : ι) :
    (c:GoldenField) * B.mulVec (goldenOrderIncl ∘ x) i =
    B.mulVec (goldenOrderIncl ∘ ((c:O) • x)) i := by
  have he : goldenOrderIncl ∘ ((c:O) • x) = (c:GoldenField) • (goldenOrderIncl ∘ x) := by
    funext j
    simp
  rw [he,Matrix.mulVec_smul]
  rfl

end FibFrame.Gates
