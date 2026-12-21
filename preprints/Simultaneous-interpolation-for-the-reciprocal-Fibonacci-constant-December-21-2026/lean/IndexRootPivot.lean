module

public import IndexStepUnit
public import IndexChargeCertificate

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass FibonacciSpacing
open FibonacciSample (entryIdeal mem_entryIdeal idealPath idealPath_entryIdeal unit_int_mod)
namespace FibFrame.Gates
open Packed

structure IndexPivotData where
  c : ℤ
  nonzero : c ≠ 0
  a : O[X]
  b : O[X]
  eqn : a * primitiveMatrix.a + b * primitiveMatrix.d = C (c:O)

def indexPivotData : IndexPivotData :=
  let h := integral_pivot
  let h' := h.choose_spec.2
  ⟨h.choose,h.choose_spec.1,h'.choose,h'.choose_spec.choose,h'.choose_spec.choose_spec⟩

variable {p e d : ℕ}

theorem indexRoot_primitive_top (h : IndexRootParameters p e d) (P : IndexPivotData)
    (hp : ¬ p ∣ P.c.natAbs) (w : ℤ) (s : Bool) :
    entryIdeal (primitiveMatrix.map (indexEval p e d (w,s))).mat = ⊤ := by
  let f := indexEval p e d (w,s)
  let A := (primitiveMatrix.map f).mat
  have hu : IsUnit (f (C (P.c:O))) := by
    simp only [f,indexEval,coe_eval₂RingHom,eval₂_C]
    exact (unit_int_mod (e:=e) h.prime_nat hp).map (indexRootBase p e d)
  have hsum : f P.a*A 0 0+f P.b*A 1 1 = f (C (P.c:O)) := by
    simpa [A,Block.mat,Block.map] using congrArg f P.eqn
  apply Ideal.eq_top_of_isUnit_mem _ _ hu
  rw [← hsum]
  exact (entryIdeal A).add_mem
    (Ideal.mul_mem_left _ _ (mem_entryIdeal A 0 0))
    (Ideal.mul_mem_left _ _ (mem_entryIdeal A 1 1))

theorem indexRootProduct_top (h : IndexRootParameters p e d) (P : IndexPivotData)
    (hp : ¬ p ∣ P.c.natAbs) (w : ℤ) (s : Bool) (H v : ℕ) (hv : v < H)
    (hR : ∀ j < H, j ≠ v → indexRawRankFree d (w+4*(j:ℤ))) :
    entryIdeal (indexGateProduct (indexRootReduce p e d) (indexRootPoint p e d w s) H).mat = ⊤ := by
  let W (j : ℕ) := primitiveMatrix.map (indexEval p e d (w+4*(j:ℤ),s))
  have hW : (fun j => primitiveMatrix.map (eval₂RingHom (indexRootReduce p e d)
    ((indexRootReduce p e d t)^j * indexRootPoint p e d w s))) = W := by
    funext j
    rw [indexRootPoint_advanceNat h]
    rfl
  unfold indexGateProduct
  rw [hW]
  have hId (k : ℕ) : indexBlockProduct W k = idealPath W k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [indexBlockProduct,idealPath,ih]
  rw [hId]
  apply idealPath_entryIdeal W hv (indexRoot_primitive_top h P hp _ s)
  intro j hj hne
  simpa only [W,Block.det_mat] using index_root_Det_unit h _ s (hR j hj hne)

theorem indexBlock_unit_of_top {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing S]
    (M : Block R) (hM : entryIdeal M.mat = ⊤) (f : R →+* S) :
    ∃ i j : Fin 2, IsUnit ((M.map f).mat i j) := by
  by_contra! h
  have hle : entryIdeal M.mat ≤ (IsLocalRing.maximalIdeal S).comap f := by
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    change f (M.mat i j) ∈ IsLocalRing.maximalIdeal S
    have hh : (M.map f).mat i j = f (M.mat i j) := by
      fin_cases i <;> fin_cases j <;> rfl
    rw [← hh]
    by_contra hu
    exact h i j (IsLocalRing.notMem_maximalIdeal.mp hu)
  have ht : (1:R) ∈ entryIdeal M.mat := by rw [hM]; trivial
  have hz : f (1:R) ∈ IsLocalRing.maximalIdeal S := hle ht
  rw [map_one,← Ideal.eq_top_iff_one] at hz
  exact (IsLocalRing.maximalIdeal.isMaximal S).ne_top hz

theorem index_one_square_seed {r : ℕ} (hr : allowed .onePos r) :
    (base (cell .onePos r))^2 ∣ T.det := by
  have hi := index_bounds hr
  have hI : index .onePos r = 1 ∨ index .onePos r = 2 := by
    have h₁ : 1 ≤ index .onePos r := hi.1
    have h₂ : index .onePos r < 3 := hi.2.1
    omega
  rw [field_factorization,pow_two]
  have hL : base (cell .onePos r) ∣ (catalogue.map base).prod :=
    List.dvd_prod (List.mem_map.mpr ⟨_,mem_catalogue _ (window_cell hr),rfl⟩)
  have hL' := hL.mul_left (X^389*C (goldenAlpha^231))
  rcases hI with ht|ht
  · have hh : cell .onePos r = (.onePos,1) := Prod.ext rfl ht
    rw [← hh]
    exact (mul_dvd_mul hL' (dvd_refl _)).mul_right _
  · have hh : cell .onePos r = (.onePos,2) := Prod.ext rfl ht
    rw [← hh]
    exact mul_dvd_mul (hL'.mul_right _) (dvd_refl _)
theorem index_one_square_hop {r : ℕ} (hr : allowed .onePos r) :
    (poly .onePos r)^2 ∣ (hop true (slot .onePos r)).det := by
  apply (map_dvd_map goldenOrderIncl incl_injective ((monic .onePos r).pow 2)).mp
  change inclPoly (poly .onePos r ^ 2) ∣ inclPoly _
  rw [map_pow,Block.map_det]
  change (G .onePos r)^2 ∣ (factor true (slot .onePos r)).det
  rw [factor_det,show place true (slot .onePos r) = -shift .onePos r from
    ((slot_loc hr).2 _).mpr rfl]
  have hu : IsUnit (C ((τ^shift .onePos r)^degree .onePos r)) :=
    (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (zpow_ne_zero _ τ_ne))).map C
  have hh : (rotate (shift .onePos r) (G .onePos r))^2 ∣ T.det := by
    rw [translate hr,mul_pow]
    exact (hu.pow 2).mul_left_dvd.mpr (index_one_square_seed hr)
  have h := map_dvd (rotate (-shift .onePos r)) hh
  rwa [map_pow,rotate_inverse] at h

theorem indexTail_hop_det_dvd (pos : Bool) (k n j : ℕ)
    (h₁ : k ≤ j) (h₂ : j < k+n) :
    (hop pos j).det ∣ (indexTail pos k n).det := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [indexTail,Block.det_mul]
    by_cases h : j=k+n
    · rw [h]
      exact dvd_mul_left _ _
    · exact (ih (by omega)).mul_right _

theorem index_one_square_tail {r : ℕ} (hr : allowed .onePos r) (h n : ℕ)
    (h₁ : h ≤ slot .onePos r) (h₂ : slot .onePos r < h+n) :
    (poly .onePos r)^2 ∣ (indexTail true h n).det :=
  (index_one_square_hop hr).trans (indexTail_hop_det_dvd true h n _ h₁ h₂)

end FibFrame.Gates
