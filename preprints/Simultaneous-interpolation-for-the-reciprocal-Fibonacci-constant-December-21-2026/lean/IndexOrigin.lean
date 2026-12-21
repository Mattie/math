module

public import IndexSquareException
public import IndexSquareMiddle

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass FibonacciSpacing
namespace FibFrame.Gates
open Packed

variable {p e d : ℕ}

theorem indexOrigin_shift (h : IndexRootParameters p e d) (w : ℤ) (s : Bool) :
    indexRootPoint p e d (w+2*d) (!s) = indexRootPoint p e d w s := by
  have hq : (indexRootY p e d) ^ ((2:ℤ)*d) = -1 := by
    rw [zpow_mul,zpow_ofNat,zpow_natCast]
    exact h.z_neg
  unfold indexRootPoint
  rw [neg_add,zpow_add,zpow_neg _ (2*(d:ℤ)),hq]
  cases s <;> simp

theorem indexOrigin_shift_eval (h : IndexRootParameters p e d) (w : ℤ) (s : Bool) :
    indexEval p e d (w+2*d,!s) = indexEval p e d (w,s) := by
  simp only [indexEval,indexOrigin_shift h]

theorem indexOrigin_one (h : IndexRootParameters p e d) (w : ℤ) (s : Bool) (r : ℕ)
    (hr : 0 < r) (pos : Bool) (hR : (2*(r:ℤ)) = if pos then w else -w) :
    indexEval p e d (w,s) (poly (if pos then .onePos else .oneNeg) r) = 0 := by
  rw [← indexOrigin_shift_eval h]
  apply indexCharge_one h _ _ _ hr pos
  split <;> split at hR <;> first | omega | contradiction

theorem index_reverse_square_seed {r : ℕ} (hr : allowed .oneNeg r) :
    (base (cell .oneNeg r))^2 ∣ T.det := by
  have hi := index_bounds hr
  have hI : index .oneNeg r = 1 ∨ index .oneNeg r = 2 := by
    have h₁ : 1 ≤ index .oneNeg r := hi.1
    have h₂ : index .oneNeg r < 3 := hi.2.1
    omega
  rw [field_factorization,pow_two]
  have hL : base (cell .oneNeg r) ∣ (catalogue.map base).prod :=
    List.dvd_prod (List.mem_map.mpr ⟨_,mem_catalogue _ (window_cell hr),rfl⟩)
  have hL' := hL.mul_left (X^389*C (goldenAlpha^231))
  rcases hI with ht|ht
  · have hh : cell .oneNeg r = (.onePos,1) := Prod.ext rfl ht
    rw [← hh]
    exact (mul_dvd_mul hL' (dvd_refl _)).mul_right _
  · have hh : cell .oneNeg r = (.onePos,2) := Prod.ext rfl ht
    rw [← hh]
    exact mul_dvd_mul (hL'.mul_right _) (dvd_refl _)
theorem index_reverse_square_hop {r : ℕ} (hr : allowed .oneNeg r) :
    (poly .oneNeg r)^2 ∣ (hop false (slot .oneNeg r)).det := by
  apply (map_dvd_map goldenOrderIncl incl_injective ((monic .oneNeg r).pow 2)).mp
  change inclPoly (poly .oneNeg r ^ 2) ∣ inclPoly _
  rw [map_pow,Block.map_det]
  change (G .oneNeg r)^2 ∣ (factor false (slot .oneNeg r)).det
  rw [factor_det,show place false (slot .oneNeg r) = -shift .oneNeg r from
    ((slot_loc hr).2 _).mpr rfl]
  have hu : IsUnit (C ((τ^shift .oneNeg r)^degree .oneNeg r)) :=
    (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (zpow_ne_zero _ τ_ne))).map C
  have hh : (rotate (shift .oneNeg r) (G .oneNeg r))^2 ∣ T.det := by
    rw [translate hr,mul_pow]
    exact (hu.pow 2).mul_left_dvd.mpr (index_reverse_square_seed hr)
  have h := map_dvd (rotate (-shift .oneNeg r)) hh
  rwa [map_pow,rotate_inverse] at h


end FibFrame.Gates
