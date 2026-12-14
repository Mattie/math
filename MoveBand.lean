module

public import Exceptional
public import Crude

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p n B m D H : ℕ} [Fact p.Prime]

theorem recenter (f : (PadicComplex p)[X]) (hf : Window m B f)
    (h1 : H ≤ m+D) (h2 : m ≤ H+D) (hn : gn 1 f = 1) :
    ∃ F : (PadicComplex p)[X], X^(B+D)*f = X^H*F ∧ F.natDegree ≤ 2*(B+D) ∧ gn 1 F = 1 := by
  obtain ⟨hd,hw⟩ := hf
  have h : X^H ∣ X^(B+D)*f := by
    apply (pow_dvd_pow X (show H ≤ B+D+(m-B) by omega)).trans
    rw [pow_add]
    exact mul_dvd_mul_left _ hw
  obtain ⟨F,hF⟩ := h
  have hgn := congrArg (gn 1) hF
  rw [gn_mul one_pos,gn_pow one_pos,gn_X,one_pow,one_mul,hn,gn_mul one_pos,
      gn_pow one_pos,gn_X,one_pow,one_mul] at hgn
  refine ⟨F,hF,?_,hgn.symm⟩
  have he := congrArg natDegree hF
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (gn1_ne hn),natDegree_X_pow,
      natDegree_mul (pow_ne_zero _ X_ne_zero) (gn1_ne hgn.symm),natDegree_X_pow] at he
  omega

theorem move_minor (g : Fin n → (PadicComplex p)[X]) (a : ℕ) (J : Fin n → ℕ) :
    minor (fun i => X^a*g i) (fun j => J j+a) = minor g J := by
  unfold minor
  congr 1
  ext i j
  simp [coeff_X_pow_mul]

theorem move_append (g : Fin n → (PadicComplex p)[X]) (a : ℕ) (f : (PadicComplex p)[X]) :
    gn 1 (initial (appendCol (fun i => X^a*g i) (X^a*f))) = gn 1 (initial (appendCol g f)) := by
  have he : appendCol (fun i => X^a*g i) (X^a*f) = fun i => X^a * appendCol g f i := by
    funext i
    cases i using Fin.lastCases <;> simp
  rw [he,init_X]

theorem move_lin (g : Fin n → (PadicComplex p)[X]) (a : ℕ) (c : Fin n → PadicComplex p) :
    lin (fun i => X^a*g i) c = X^a * lin g c := by
  simp only [lin,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
end Multiplicity
