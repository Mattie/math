module

public import GateSuccessor
public import GateVanishing
public import ThinFinite

@[expose] public section

/- The retained finite divisor only uses row transport. No inverse of a
singular matrix in any quotient is used. -/
set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass
namespace FibFrame.Gates
open Packed

theorem advance_rotate (M : Block O[X]) :
    (M.map inclPoly).map (rotate 1) = (M.map advance).map inclPoly := by
  rw [Block.map_map,Block.map_map,advance,incl_comp,incl_t,rotate,zpow_one]

theorem walk_forward (h : ℕ) :
    (walk true (h+1)).map (rotate 1) = T.mul (walk true h) := by
  rw [walk,advance_rotate,U_forward,Block.map_mul]
  rfl

theorem walk_reverse (h : ℕ) :
    walk false (h+1) = T.adj.mul ((walk false h).map (rotate 1)) := by
  rw [walk,U_reverse,Block.map_mul,Block.map_adj,walk,advance_rotate]
  rfl

theorem path_step {m : Mode} {r : ℕ} (hc : continues m r) :
    ∃ k, T.mul (path m r) = ((path m (next m r)).map (rotate 1)).scale k := by
  have h := next_height hc
  unfold path
  cases hp : m.positive
  · rw [hp,ite_eq_right (by decide : ¬ false = true)] at h
    refine ⟨T.det,?_⟩
    rw [h,walk_reverse,← Block.mul_assoc,Block.mul_own_adj,Block.scale_eye_mul]
  · rw [hp,ite_eq_left rfl] at h
    exact ⟨1,by rw [h,walk_forward,Block.scale_one]⟩

section General
variable {K : Type*} [Field K]
theorem carries_vanish {g g' : K[X]} {A : K[X] × K[X]} {M N P : Block K[X]}
    {c k : K[X]} (hv : vanish g' A N) (hg : g ∣ (compRingHom c) g')
    (he : P.mul M = (N.map (compRingHom c)).scale k) (j : ℕ) :
    g ∣ Thin.contract (A.1.comp c * P.a + A.2.comp c * P.c,
        A.1.comp c * P.b + A.2.comp c * P.d) (chooseColumn M j).1 (chooseColumn M j).2 := by
  have hd := (hg.trans (map_dvd (compRingHom c) (vanish_choice hv j))).mul_left k
  have hl : Thin.contract (A.1.comp c * P.a + A.2.comp c * P.c,
        A.1.comp c * P.b + A.2.comp c * P.d) (chooseColumn M j).1 (chooseColumn M j).2 =
      Thin.contract (A.1.comp c,A.2.comp c) (chooseColumn (P.mul M) j).1
        (chooseColumn (P.mul M) j).2 := by
    simp only [Thin.contract,chooseColumn,Block.mul]
    ring
  rw [hl,he]
  convert hd using 1
  simp only [Thin.contract,chooseColumn,Block.scale,Block.map,map_add,map_mul,
    map_natCast,coe_compRingHom_apply]
  ring
end General

theorem determinant_step {m : Mode} {r : ℕ} {A : GoldenField[X] × GoldenField[X]}
    (hr : allowed m r) (hc : continues m r)
    (ha : G m r ∣ Thin.contract A (column m r).1 (column m r).2)
    (hb : G m (next m r) ∣ Thin.contract A (column m (next m r)).1 (column m (next m r)).2) :
    G m r ∣ rowDet A (transferRow τ T.a T.b T.c T.d A) := by
  obtain ⟨k,hk⟩ := path_step hc
  have hd := divides_next hr hc
  rw [rotate,zpow_one] at hd hk
  exact dvd_rowDet_of_primitive (primitive_column hr) ha
    (carries_vanish (path_vanish (next_allowed hr hc) hb) hd hk (pick m r))

end FibFrame.Gates
