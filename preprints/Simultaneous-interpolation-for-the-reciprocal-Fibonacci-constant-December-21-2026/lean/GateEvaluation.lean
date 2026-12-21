module

public import BoundedCounts
public import OneColumn

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass Finset
open scoped goldenRatio
namespace FibFrame.Gates
open Packed
open FibonacciSpacing FibonacciPrimary
variable {n J N k : ℕ}

theorem evaluated_remainder {b : Cell} (hb : allowed b.1 b.2) (dual : Bool)
    (i : Fiber b) (p : GoldenField[X]) :
    (∑ j : Fiber b, (site dual b i)^j.val *
        placeMap dual ((p %ₘ G b.1 b.2).coeff j.val)) =
      p.eval₂ (placeMap dual) (site dual b i) := by
  have hm : (G b.1 b.2).natDegree = (poly b.1 b.2).natDegree :=
    (monic b.1 b.2).natDegree_map goldenOrderIncl
  have hd : (p %ₘ G b.1 b.2).natDegree < (poly b.1 b.2).natDegree := by
    by_cases hz : p %ₘ G b.1 b.2 = 0
    · rw [hz,natDegree_zero]
      exact degree_pos _ _
    · rw [natDegree_lt_iff_degree_lt hz,← hm,← degree_eq_natDegree (G_monic _ _).ne_zero]
      exact degree_modByMonic_lt _ (G_monic _ _)
  have hr : (G b.1 b.2).eval₂ (placeMap dual) (site dual b i) = 0 := site_eval _ hb i
  rw [← eval₂_modByMonic_eq_self_of_root (p:=p) hr,eval₂_eq_sum_range' _ hd,
    ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun j _ => mul_comm .. 

def adjustedGate (dual : Bool) (b : Cell) (i : Fiber b) :=
  jetGateColumn ((placeMap dual).comp goldenOrderIncl) b.1.positive
    (site dual b i) (height b.1 b.2) (pick b.1 b.2)

def adjuster (dual : Bool) (b : Cell) (i : Fiber b) :=
  gateScale ((placeMap dual).comp goldenOrderIncl) b.1.positive (site dual b i) (height b.1 b.2)

theorem adjusted_evaluation (dual : Bool) (b : Cell) (i : Fiber b) (r : Bool) :
    adjuster dual b i * (component r (column b.1 b.2)).eval₂ (placeMap dual) (site dual b i) =
      component r (adjustedGate dual b i) := by
  rw [column_eq,adjustedGate,jetGateColumn_apply]
  cases r <;> simp [adjuster,component,inclPoly,eval₂_map]

theorem adjusted_swap {b : Cell} (hb : allowed b.1 b.2) (i : Fiber b) :
    adjustedGate true b i =
      (plusComplex mirrorRatio^height b.1 b.2) • adjustedGate false b i := by
  simpa [adjustedGate,site,placeMap,complex_comp] using mirror_column plusComplex b.1.positive (point_ne hb i)
    (height b.1 b.2) (pick b.1 b.2)

theorem adjusters_mul {b : Cell} (hb : allowed b.1 b.2) (i : Fiber b) :
    adjuster false b i * adjuster true b i = 1 := by
  change gateScale (plusComplex.comp goldenOrderIncl) b.1.positive (point b i) (height b.1 b.2) *
    gateScale (minusComplex.comp goldenOrderIncl) b.1.positive (point b i)⁻¹ (height b.1 b.2) = 1
  rw [← complex_comp,mirror_scale,mul_inv_cancel₀ (scale_ne plusComplex _ (point_ne hb i) _)]

def placeEntries (n J N : ℕ) (u v : ℤ) (dual : Bool) :=
  (fieldMatrix n J u v (N+1)).map (placeMap dual)

def gatePart (n J N : ℕ) (u v : ℤ) (dual : Bool) :=
  (placeEntries n J N u v dual).submatrix (fun i : RootIndex n => .inl (.inl i)) id

theorem evaluated_gate (J N : ℕ) (u v : ℤ) (dual : Bool) (b : (cells n : Type))
    (i : Fiber b.val) (q : Source (N+1)) :
    adjuster dual b.val i * (evaluationMatrix n dual * gatePart n J N u v dual) ⟨b,i⟩ q =
      (site dual b.val i)^exponent q * component (side q) (adjustedGate dual b.val i) := by
  rw [evaluation_apply]
  simp only [gatePart,placeEntries,Matrix.submatrix_apply,Matrix.map_apply,id_eq,basis_gate]
  rw [evaluated_remainder (mem_cells_real.mp b.property).1,eval₂_mul,eval₂_X_pow,
    mul_left_comm,adjusted_evaluation]

end FibFrame.Gates
