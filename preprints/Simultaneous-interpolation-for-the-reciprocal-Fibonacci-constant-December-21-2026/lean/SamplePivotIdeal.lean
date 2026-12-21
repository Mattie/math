module

public import SampleTransfer
public import IntegralPivot

@[expose] public section

namespace FibonacciSample
open Matrix Polynomial
variable {R : Type*} [CommRing R]

def entryIdeal (M : Matrix (Fin 2) (Fin 2) R) : Ideal R :=
  Ideal.span (Set.range fun ij : Fin 2 × Fin 2 => M ij.1 ij.2)

theorem mem_entryIdeal (M : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) :
    M i j ∈ entryIdeal M := Ideal.subset_span ⟨(i,j),rfl⟩

theorem entryIdeal_mul_left (P M : Matrix (Fin 2) (Fin 2) R) :
    entryIdeal (P*M) ≤ entryIdeal M := by
  apply Ideal.span_le.mpr
  rintro x ⟨⟨i,j⟩,rfl⟩
  change (P*M) i j ∈ entryIdeal M
  rw [Matrix.mul_apply]
  exact Submodule.sum_mem _ (fun k _ => Ideal.mul_mem_left _ _ (mem_entryIdeal M k j))

theorem entryIdeal_mul_right (M P : Matrix (Fin 2) (Fin 2) R) :
    entryIdeal (M*P) ≤ entryIdeal M := by
  apply Ideal.span_le.mpr
  rintro x ⟨⟨i,j⟩,rfl⟩
  change (M*P) i j ∈ entryIdeal M
  rw [Matrix.mul_apply]
  exact Submodule.sum_mem _ (fun k _ => Ideal.mul_mem_right _ _ (mem_entryIdeal M i k))

theorem entryIdeal_unit_scalar {M : Matrix (Fin 2) (Fin 2) R} {u : R} (hu : IsUnit u) :
    entryIdeal (u • M) = entryIdeal M := by
  obtain ⟨v,rfl⟩ := hu
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro x ⟨⟨i,j⟩,rfl⟩
    change ((v:R) • M) i j ∈ entryIdeal M
    exact Ideal.mul_mem_left _ _ (mem_entryIdeal M i j)
  · apply Ideal.span_le.mpr
    rintro x ⟨⟨i,j⟩,rfl⟩
    change M i j ∈ entryIdeal ((v:R) • M)
    have h := Ideal.mul_mem_left (entryIdeal ((v:R) • M)) (↑v⁻¹:R)
      (mem_entryIdeal ((v:R) • M) i j)
    have he : (↑v⁻¹:R)*(((v:R) • M) i j) = M i j := by
      simp only [Matrix.smul_apply,smul_eq_mul,← mul_assoc,Units.inv_mul,one_mul]
    rw [he] at h
    exact h

theorem entryIdeal_of_left_invertible (P M : Matrix (Fin 2) (Fin 2) R) (hP : IsUnit P.det) :
    entryIdeal (P*M) = entryIdeal M := by
  apply le_antisymm (entryIdeal_mul_left _ _)
  have h := entryIdeal_mul_left P.adjugate (P*M)
  rw [← mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul,
    entryIdeal_unit_scalar hP] at h
  exact h

theorem entryIdeal_of_right_invertible (M P : Matrix (Fin 2) (Fin 2) R) (hP : IsUnit P.det) :
    entryIdeal (M*P) = entryIdeal M := by
  apply le_antisymm (entryIdeal_mul_right _ _)
  have h := entryIdeal_mul_right (M*P) P.adjugate
  rw [mul_assoc,Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one,
    entryIdeal_unit_scalar hP] at h
  exact h

theorem entryIdeal_adjugate (M : Matrix (Fin 2) (Fin 2) R) :
    entryIdeal M.adjugate = entryIdeal M := by
  have h (A : Matrix (Fin 2) (Fin 2) R) : entryIdeal A.adjugate ≤ entryIdeal A := by
    apply Ideal.span_le.mpr
    rintro x ⟨⟨i,j⟩,rfl⟩
    fin_cases i <;> fin_cases j <;> simp only [Matrix.adjugate_fin_two]
    · exact mem_entryIdeal A 1 1
    · exact Submodule.neg_mem _ (mem_entryIdeal A 0 1)
    · exact Submodule.neg_mem _ (mem_entryIdeal A 1 0)
    · exact mem_entryIdeal A 0 0
  apply le_antisymm (h M)
  have hh := h M.adjugate
  simpa [Matrix.adjugate_adjugate'] using hh

private theorem multiple_in_image (A : Matrix (Fin 2) (Fin 2) R) (v : Fin 2 → R)
    (hv : A.mulVec v = 0) (i j : Fin 2) :
    ∃ w : Fin 2 → R, A.adjugate.mulVec w = (A i j) • v := by
  have hr (k : Fin 2) : A k 0 * v 0 + A k 1 * v 1 = 0 := by
    have H := congrFun hv k
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two] using H
  fin_cases i <;> fin_cases j
  · refine ⟨![0,v 1],?_⟩
    funext k
    fin_cases k <;> simp [Matrix.adjugate_fin_two,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    linear_combination -hr 0
  · refine ⟨![0,-v 0],?_⟩
    funext k
    fin_cases k <;> simp [Matrix.adjugate_fin_two,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    linear_combination -hr 0
  · refine ⟨![-v 1,0],?_⟩
    funext k
    fin_cases k <;> simp [Matrix.adjugate_fin_two,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    linear_combination -hr 1
  · refine ⟨![v 0,0],?_⟩
    funext k
    fin_cases k <;> simp [Matrix.adjugate_fin_two,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    linear_combination -hr 1

theorem kernel_in_image_of_unit_ideal (A : Matrix (Fin 2) (Fin 2) R) (hA : entryIdeal A = ⊤)
    (v : Fin 2 → R) (hv : A.mulVec v = 0) : ∃ w : Fin 2 → R, A.adjugate.mulVec w = v := by
  let J : Ideal R :=
    { carrier := {t | ∃ w : Fin 2 → R, A.adjugate.mulVec w = t • v}
      zero_mem' := ⟨0,by simp⟩
      add_mem' := by
        intro a b ha hb
        obtain ⟨x,hx⟩ := ha
        obtain ⟨y,hy⟩ := hb
        exact ⟨x+y,by rw [Matrix.mulVec_add,hx,hy,add_smul]⟩
      smul_mem' := by
        intro a b hb
        obtain ⟨y,hy⟩ := hb
        exact ⟨a • y,by rw [Matrix.mulVec_smul,hy,smul_smul]; rfl⟩ }
  have hsub : entryIdeal A ≤ J := by
    apply Ideal.span_le.mpr
    rintro x ⟨⟨i,j⟩,rfl⟩
    exact multiple_in_image A v hv i j
  have h1 : (1:R) ∈ entryIdeal A := by rw [hA]; trivial
  obtain ⟨w,hw⟩ := hsub h1
  exact ⟨w,by simpa only [one_smul] using hw⟩

theorem row_annihilates_image (A : Matrix (Fin 2) (Fin 2) R) (hA : entryIdeal A = ⊤)
    {u v : Fin 2 → R} (hv : A.mulVec v = 0) (hu : u ᵥ* A.adjugate = 0) :
    u ⬝ᵥ v = 0 := by
  obtain ⟨w,hw⟩ := kernel_in_image_of_unit_ideal A hA v hv
  rw [← hw,Matrix.dotProduct_mulVec,hu,zero_dotProduct]

theorem primitive_entryIdeal {p e : ℕ} {x : ModGolden p e}
    {z : ℤ} {U V : FibFrame.Packed.O[X]}
    (hz : IsUnit (reduce p e (z:FibFrame.Packed.O)))
    (h : U*FibFrame.Packed.primitiveMatrix.a + V*FibFrame.Packed.primitiveMatrix.d = C (z:FibFrame.Packed.O)) :
    entryIdeal (FibFrame.Packed.primitiveMatrix.map (eval₂RingHom (reduce p e) x)).mat = ⊤ := by
  let f := eval₂RingHom (reduce p e) x
  let W := (FibFrame.Packed.primitiveMatrix.map f).mat
  have hh := congrArg f h
  have hsum :
      f U*W 0 0+f V*W 1 1 = reduce p e (z:FibFrame.Packed.O) := by
    simpa [W,FibFrame.Block.mat,FibFrame.Block.map] using hh
  apply Ideal.eq_top_of_isUnit_mem _ _ hz
  rw [← hsum]
  exact (entryIdeal W).add_mem
    (Ideal.mul_mem_left _ _ (mem_entryIdeal W 0 0))
    (Ideal.mul_mem_left _ _ (mem_entryIdeal W 1 1))

end FibonacciSample
