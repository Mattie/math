module

public import CoordinateValues
public import Mathlib.Algebra.Polynomial.Eval.Subring

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin
open scoped PowerSeries
namespace FibFrame.Gates
open Packed

def clearsSeries (w : GoldenField⟦X⟧) (D : ℕ) :=
  ∀ n, ∃ z : O, goldenOrderIncl z = (D : GoldenField)^n * PowerSeries.coeff n w

theorem clears_mul {w : GoldenField⟦X⟧} {D : ℕ}
    (h : clearsSeries w D) (E : ℕ) : clearsSeries w (D*E) := by
  intro n
  obtain ⟨z,hz⟩ := h n
  exact ⟨z*(E:O)^n, by rw [map_mul,map_pow,map_natCast,hz,Nat.cast_mul,mul_pow];ring⟩

theorem common_clear : ∃ D : ℕ, 0 < D ∧ clearsSeries minusJet D ∧ clearsSeries plusJet D := by
  obtain ⟨D,hD,h₁⟩ := minusJet_arithmetic
  obtain ⟨E,hE,h₂⟩ := plusJet_arithmetic
  refine ⟨D*E,Nat.mul_pos hD hE,clears_mul h₁ E,?_⟩
  rw [Nat.mul_comm D]
  exact clears_mul h₂ D

theorem clears_trunc {w : GoldenField⟦X⟧} {D : ℕ} (h : clearsSeries w D) (J : ℕ) :
    ∃ p : O[X], inclPoly p = C ((D:GoldenField)^J) * w.trunc J := by
  apply (Polynomial.mem_map_range goldenOrderIncl).mpr
  intro n
  rw [coeff_C_mul,PowerSeries.coeff_trunc]
  by_cases hn : n < J
  · obtain ⟨z,hz⟩ := h n
    refine ⟨(D:O)^(J-n) * z,?_⟩
    rw [map_mul,map_pow,map_natCast,hz,← mul_assoc,← pow_add,Nat.sub_add_cancel hn.le,ite_eq_left hn]
  · rw [ite_eq_right hn,mul_zero]
    exact ⟨0,map_zero _⟩

theorem clears_coordinate {w : GoldenField⟦X⟧} {D : ℕ} (h : clearsSeries w D) (J i : ℕ)
    (a b : O[X]) : ∃ z : O, goldenOrderIncl z = (D:GoldenField)^J *
      (inclPoly a + inclPoly b * w.trunc J).coeff i := by
  obtain ⟨p,hp⟩ := clears_trunc h J
  refine ⟨(C ((D:O)^J)*a + b*p).coeff i,?_⟩
  rw [← coeff_map,← coeff_C_mul]
  change (inclPoly _).coeff i = _
  rw [map_add,map_mul,map_mul,incl_C,map_pow,map_natCast,hp,mul_add,mul_left_comm (C _) (inclPoly b)]

theorem flip_map {R S : Type*} [CommRing R] [CommRing S] (N : ℕ)
    (f : R →+* S) (A : R[X] × R[X]) :
    flipPair N (Prod.map (mapRingHom f) (mapRingHom f) A) =
    Prod.map (mapRingHom f) (mapRingHom f) (flipPair N A) :=
  Prod.ext (reflect_map _ _ _) (reflect_map _ _ _)

theorem clear_both {D : ℕ} (hm : clearsSeries minusJet D) (hp : clearsSeries plusJet D)
    {k n J : ℕ} (u v : ℤ) (x : Source k → O) (i : AnalyticCoord J) :
    ∃ z : O, goldenOrderIncl z = (D:GoldenField)^J *
      (fieldMatrix n J u v k).mulVec (goldenOrderIncl ∘ x) (.inr i) := by
  cases i with
  | inl i =>
    rw [coordinate_zero,input_map]
    exact clears_coordinate hm J i (input x).1 (input x).2
  | inr i =>
    rw [coordinate_infty,input_map,flip_map]
    exact clears_coordinate hp J i (flipPair (k-1) (input x)).1 (flipPair (k-1) (input x)).2

end FibFrame.Gates
