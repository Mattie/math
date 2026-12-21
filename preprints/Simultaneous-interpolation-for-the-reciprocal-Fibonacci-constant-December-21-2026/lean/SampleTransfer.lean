module

public import SampleResidue
public import IndexCrossing
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

namespace FibonacciSample
open Matrix

section
variable {R S : Type*} [CommRing R] [CommRing S]
variable (f : R →+* S)

theorem vanishing_of_scaled_path (M : Matrix (Fin 2) (Fin 2) R)
    (x z : Fin 2 → R) (a b : R) (h : a • M.mulVec x = b • z)
    (hb : IsUnit (f b)) (u : Fin 2 → S) (hu : u ᵥ* M.map f = 0) :
    u ⬝ᵥ (f ∘ z) = 0 := by
  have he : f a • (M.map f).mulVec (f ∘ x) = f b • (f ∘ z) := by
    funext i
    have hi := congrArg f (congrFun h i)
    simpa [Matrix.mulVec, dotProduct] using hi
  have h0 : u ⬝ᵥ (f a • (M.map f).mulVec (f ∘ x)) = 0 := by
    rw [dotProduct_smul, Matrix.dotProduct_mulVec,hu,zero_dotProduct,smul_zero]
  rw [he, dotProduct_smul] at h0
  exact hb.mul_right_eq_zero.mp h0

theorem cancel_power_on_path (M : Matrix (Fin 2) (Fin 2) R) (x z : Fin 2 → R)
    (H a b : R) (hH : ∀ t : R, H*t = 0 → t = 0)
    (h : (H*a) • M.mulVec x = (H*b) • z) :
    a • M.mulVec x = b • z := by
  funext i
  have hh := congrFun h i
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc] at hh ⊢
  apply sub_eq_zero.mp
  apply hH
  rw [mul_sub, hh, sub_self]

theorem kernel_of_double_crossing (M : Matrix (Fin 2) (Fin 2) R)
    (x z : Fin 2 → R) (H a b c : R)
    (hH : ∀ t : R, H*t=0 → t=0) (hf : f H = 0)
    (hpath : a • M.mulVec x = (H*b) • z)
    (hdet : M.det = H^2*c) (hb : IsUnit (f b)) :
    (M.map f).adjugate.mulVec (f ∘ z) = 0 := by
  have he := congrArg (fun w => M.adjugate.mulVec w) hpath
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec, hdet, Matrix.mulVec_smul] at he
  have hq : (H*(a*H*c)) • x = (H*b) • M.adjugate.mulVec z := by
    simpa only [smul_smul, show a*(H^2*c)=H*(a*H*c) by ring] using he
  have hc : (a*H*c) • x = b • M.adjugate.mulVec z := by
    funext i
    have hi := congrFun hq i
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc] at hi ⊢
    apply sub_eq_zero.mp
    apply hH
    rw [mul_sub]
    linear_combination hi
  have hzero (i : Fin 2) : f b * ((M.map f).adjugate.mulVec (f ∘ z)) i = 0 := by
    have hh := congrArg f (congrFun hc i)
    change f b * ((f.mapMatrix M).adjugate.mulVec (f ∘ z)) i = 0
    rw [← f.map_adjugate M]
    simpa [Matrix.mulVec,dotProduct,hf,RingHom.mapMatrix_apply] using hh.symm
  funext i
  exact hb.mul_right_eq_zero.mp (hzero i)

theorem vanishing_of_double_crossing (M : Matrix (Fin 2) (Fin 2) R)
    (x z : Fin 2 → R) (H a b c : R)
    (hH : ∀ t : R, H*t=0 → t=0) (hf : f H = 0)
    (hpath : a • M.mulVec x = (H*b) • z) (hdet : M.det = H^2*c)
    (hb : IsUnit (f b)) (i j : Fin 2) (hpivot : IsUnit ((M.map f).adjugate i j))
    (u : Fin 2 → S) (hu : u ᵥ* M.map f = 0) :
    u ⬝ᵥ (f ∘ z) = 0 := by
  obtain ⟨w,hw⟩ := FibonacciSpacing.kernel_mem_adjugate_image (M.map f).adjugate i j hpivot
    _ (kernel_of_double_crossing f M x z H a b c hH hf hpath hdet hb)
  rw [← hw, Matrix.adjugate_adjugate', Fintype.card_fin, Nat.sub_self, pow_zero, one_smul,
    Matrix.dotProduct_mulVec, hu, zero_dotProduct]

end

theorem sample_divisibility_of_scaled_path {p e : ℕ}
    (M : Matrix (Fin 2) (Fin 2) FibFrame.Packed.O)
    (x z u : Fin 2 → FibFrame.Packed.O) (a b : FibFrame.Packed.O)
    (h : a • M.mulVec x = b • z) (hb : IsUnit (reduce p e b))
    (hu : (reduce p e ∘ u) ᵥ* M.map (reduce p e) = 0) :
    (p^e : FibFrame.Packed.O) ∣ u ⬝ᵥ z := by
  apply (reduce_zero_iff _).mp
  have hh := vanishing_of_scaled_path (reduce p e) M x z a b h hb _ hu
  simpa [dotProduct] using hh

end FibonacciSample
