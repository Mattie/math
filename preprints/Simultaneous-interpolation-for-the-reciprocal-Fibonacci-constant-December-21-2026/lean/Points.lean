module

public import MirrorWalk
public import RadiusCore
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass Finset
open scoped goldenRatio
namespace FibFrame.Gates
open Packed

abbrev Fiber (b : Cell) := Fin (poly b.1 b.2).natDegree

def pointSet (b : Cell) := ((G b.1 b.2).map plusComplex).roots.toFinset

theorem degree_complex (b : Cell) (f : GoldenField →+* ℂ) :
    ((G b.1 b.2).map f).natDegree = (poly b.1 b.2).natDegree := by
  rw [(G_monic _ _).natDegree_map]
  exact (monic _ _).natDegree_map goldenOrderIncl

theorem point_card (b : Cell) : (pointSet b).card = (poly b.1 b.2).natDegree := by
  rw [pointSet,Multiset.toFinset_card_of_nodup (nodup_roots (G_separable _ _).map),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots,degree_complex]

def pointEquiv (b : Cell) : Fiber b ≃ (pointSet b : Type) :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (point_card b))).symm

def point (b : Cell) (i : Fiber b) : ℂ := (pointEquiv b i).val

theorem point_inj (b : Cell) : Function.Injective (point b) :=
  fun _ _ h => (pointEquiv b).injective (Subtype.ext h)

theorem point_eval (b : Cell) (i : Fiber b) :
    eval₂RingHom plusComplex (point b i) (G b.1 b.2) = 0 := by
  have h : point b i ∈ pointSet b := (pointEquiv b i).property
  rw [pointSet,Multiset.mem_toFinset,mem_roots ((G_monic _ _).map _).ne_zero,IsRoot,eval_map] at h
  exact h

theorem point_ne {b : Cell} (hb : allowed b.1 b.2) (i : Fiber b) : point b i ≠ 0 := by
  simpa only [coe_eval₂RingHom,eval₂_X] using gate_nonzero hb (point_eval b i)

def coordPoint {n : ℕ} (i : RootIndex n) := point i.1.val i.2
theorem rootAllowed {n : ℕ} (i : RootIndex n) : allowed i.1.val.1 i.1.val.2 :=
  (mem_cells_real.mp i.1.property).1
theorem coord_ne {n : ℕ} (i : RootIndex n) : coordPoint i ≠ 0 := point_ne (rootAllowed i) _

theorem coord_injective (n : ℕ) : Function.Injective (coordPoint (n:=n)) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ (h : point b.val i = point c.val j)
  have he := point_eval c.val j
  rw [← h] at he
  obtain ⟨hm,hr⟩ := common_root (mem_cells_real.mp b.property).1
    (mem_cells_real.mp c.property).1 (point_eval _ i) he
  have hbc : b = c := Subtype.ext (Prod.ext hm hr)
  subst c
  rw [point_inj b.val h]

def pointLevel (b : Cell) : ℤ := shift b.1 b.2 * 48-depth (cell b.1 b.2)
theorem point_power {b : Cell} (hb : allowed b.1 b.2) (i : Fiber b) :
    point b i ^ 48 = plusComplex τ ^ pointLevel b := by
  simpa only [coe_eval₂RingHom,eval₂_X,eval₂_C,map_zpow₀,pointLevel] using gate_power hb (point_eval b i)

def signedRadius (b : Cell) := if b.1.positive then radius b else -radius b

theorem point_level {b : Cell} (hb : allowed b.1 b.2) :
    (pointLevel b:ℝ) = 24*signedRadius b := by
  have hs : 0 < (b.1.slope:ℝ) := by exact_mod_cast (slope_range _).1
  have hl : pointLevel b * (b.1.slope:ℤ) = if b.1.positive then (24*b.2:ℤ) else -(24*b.2:ℤ) := by
    have hl := level hb
    unfold pointLevel
    split <;> split at hl <;> first | contradiction | linarith
  have h : (pointLevel b:ℝ) * (b.1.slope:ℝ) =
      if b.1.positive then (24*b.2:ℝ) else -(24*b.2:ℝ) := by exact_mod_cast hl
  apply mul_right_cancel₀ hs.ne'
  rw [h,signedRadius,radius]
  split <;> field_simp

theorem point_norm {b : Cell} (hb : allowed b.1 b.2) (i : Fiber b) :
    ‖point b i‖ = Real.exp (jetPhiLog*signedRadius b) := by
  have h := congrArg (fun z : ℂ => Real.log ‖z‖) (point_power hb i)
  simp only [norm_pow,norm_zpow,show ‖plusComplex τ‖ = _ from plusComplex_tau_norm,
    Real.log_zpow,Real.log_pow,Real.log_exp,point_level hb] at h
  rw [← Real.exp_log (norm_pos_iff.mpr (point_ne hb i))]
  congr 1
  push_cast at h
  linarith

end FibFrame.Gates
