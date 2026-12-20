module

public import Remainders

@[expose] public section

/-! The rule that every observed rectangle satisfies. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals
open Erdos406Runs.Witness Erdos406Runs.Restart Finset

variable {J n a p h : ℕ} {c S : ℤ} {U : Rows} {W : ℕ → ℤ}

theorem residueShape (hj : 3 ≤ J)
    (sm : -(3:ℤ)^h ≤ 3^(2*J)*S ∧ 3^(2*J)*S ≤ 3^h)
    (form : Form U (2*J) h n c S) (win : ∀ j ≤ J, Visible h n (U j) (W j)) :
    Shape J n c W := by
  have cl (j : ℕ) (h' : j ≤ J) := (win j h').1
  refine ⟨diff U h 0,leading U h,?_⟩
  intro j bj
  obtain ⟨z,e⟩ := diffSteps form bj
  rw [exactError cl form sm hj bj,pow_add] at e
  have eq : diff U h j = diff U h 0 + slope j*c + 3^n*z := by
    apply mul_left_cancel₀ (pos3i h).ne'
    linear_combination e
  refine ⟨⟨(leadingBit cl bj.le).1,(leadingBit cl bj.le).2.1⟩,?_⟩
  have ht (i : ℕ) (hi : i ≤ J) : top U h i ≡ W i [ZMOD (3:ℤ)^n] := (win i hi).2
  apply ((ht (j+1) bj).sub ((ht j bj.le).mul_left 3)).symm.trans
  unfold diff at eq
  rw [show top U h (j+1)-3*top U h j = diff U h 0+leading U h j+slope j*c+3^n*z by
    unfold diff; omega]
  exact Int.add_mul_emod_self_left ..

theorem mustFit (hj : 3 ≤ J) (obs : HasArray J n c W) : Shape J n c W := by
  obtain ⟨a,p,x,e,ha,r,hp,cut,win⟩ := obs
  obtain ⟨U,hx,eq⟩ := rowsOfPower ha hp
  obtain ⟨S,small,form⟩ := powerForm ha hx r cut
  exact residueShape hj small form (fun j h => by rw [←eq]; exact win j h)

end Erdos406Runs.Intervals
