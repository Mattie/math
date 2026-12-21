module

public import SampleOneCrossing
public import IndexWalkCompose

@[expose] public section

noncomputable section
namespace FibonacciSample
open Finset Matrix FibFrame

theorem entryIdeal_eye_top {R : Type*} [CommRing R] :
    entryIdeal (Block.eye : Block R).mat = ⊤ := by
  apply Ideal.eq_top_of_isUnit_mem _ _ (isUnit_one : IsUnit (1:R))
  exact mem_entryIdeal (Block.eye : Block R).mat 0 0

def idealPath {R : Type*} [CommRing R] (W : ℕ → Block R) : ℕ → Block R
  | 0 => Block.eye
  | h+1 => (W h).mul (idealPath W h)

theorem idealPath_det_unit {R : Type*} [CommRing R] {W : ℕ → Block R} {h : ℕ}
    (hU : ∀ j < h, IsUnit (W j).mat.det) : IsUnit (idealPath W h).mat.det := by
  induction h with
  | zero => simp [idealPath,Block.det_mat]
  | succ h ih =>
    rw [idealPath,indexBlock_mat_mul,Matrix.det_mul]
    exact (hU h (Nat.lt_succ_self _)).mul (ih fun j hj => hU j (by omega))

theorem idealPath_entryIdeal {R : Type*} [CommRing R] (W : ℕ → Block R) {h v : ℕ}
    (hv : v < h) (hTop : entryIdeal (W v).mat = ⊤)
    (hU : ∀ j < h, j ≠ v → IsUnit (W j).mat.det) :
    entryIdeal (idealPath W h).mat = ⊤ := by
  induction h with
  | zero => omega
  | succ h ih =>
    rw [idealPath,indexBlock_mat_mul]
    by_cases ht : v=h
    · subst v
      rw [entryIdeal_of_right_invertible _ _ (idealPath_det_unit fun j hj => hU j (by omega) (by omega))]
      exact hTop
    · rw [entryIdeal_of_left_invertible _ _ (hU h (by omega) (Ne.symm ht))]
      exact ih (by omega) (fun j hj hjv => hU j (by omega) hjv)

theorem unit_int_mod {p e : ℕ} (hp : p.Prime) {z : ℤ} (hz : ¬p ∣ z.natAbs) :
    IsUnit (reduce p e (z:O)) := by
  obtain hz' | hz' := Int.natAbs_eq z
  · have he : (z:O) = (z.natAbs:O) := by
      simpa only [Int.cast_natCast] using congrArg (fun x : ℤ => (x:O)) hz'
    rw [he,map_natCast]
    exact unit_nat_mod hp hz
  · have hs : z = -(z.natAbs:ℤ) := by omega
    have he : (z:O) = -(z.natAbs:O) := by
      simpa only [Int.cast_neg,Int.cast_natCast] using congrArg (fun x : ℤ => (x:O)) hs
    rw [he,map_neg,map_natCast]
    exact (unit_nat_mod hp hz).neg

end FibonacciSample
