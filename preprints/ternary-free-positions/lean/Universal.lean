module

public import Prescribe
public import MarkCluster
public import SevenWords

@[expose] public section

/-! Uniform realization by genuine powers. The cut is common to all coefficients. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals
open Erdos406Runs.Witness Erdos406Runs.Restart Finset

variable {J n a p : ℕ} {x c : ℤ}

/-- One scale and one cut for all coefficients. The first residue depends
only on the coefficient. An optional guard of length l is allowed. -/
theorem construct (hn : 0 < n) (J l : ℕ) :
    ∃ a p : ℕ, a ≤ 9900*span J (l+n)*(208*n)^4+2 ∧
    ∀ c : ℤ, ∃ x : ℤ, Interior a p J (l+n) x (3^l*c) ∧
      Realizes a p J (l+n) x (3^l*c) := by
  obtain ⟨G,hG,build⟩ := MarkPlan.layouts hn J l
  refine ⟨layer G,startAt G,?_,?_⟩
  · unfold layer shift run
    rw [mul_assoc 3] at hG
    rw [mul_assoc 9900]
    omega
  intro c
  obtain ⟨P,hP,lt,e⟩ := inverseEight c n
  obtain ⟨d⟩ := build P hP lt
  have h : 8*(3^l*P) ≡ 3^l*c [ZMOD (3:ℤ)^(l+n)] := by
    rw [mul_left_comm 8,pow_add]
    exact e.mul_left'
  exact ⟨d.x,d.interior h,d.realize h⟩

theorem universal (hn : 0 < n) (J : ℕ) :
    ∃ a p : ℕ, a ≤ 9900*(n+2*J+6)*(208*n)^4+2 ∧
    ∀ c : ℤ, ∃ x : ℤ, Interior a p J n x c ∧ Realizes a p J n x c := by
  simpa only [zero_add,pow_zero,one_mul,span] using construct hn J 0

lemma realizeClean (all : Realizes a p J n x c)
    (pass : Works J n c) (N M : ℕ) :
    ∃ e > N, AtPower a e x ∧ CleanTo M (actual a e 0) ∧
      ∀ j ≤ J, CleanTo (height a+p+n) (actual a e j) := by
  obtain ⟨w,y,h⟩ := pass
  obtain ⟨e,he,ok,clean,win⟩ := all w y N M
  have lo : CleanTo n w := by
    simpa [Pattern,aa,cc,curve,Erdos406Runs.FirstZeroLow.A] using h 0 (by omega)
  exact ⟨e,he,ok,clean lo,fun j hj => (win j hj).clean (h j hj)⟩

lemma sufficient (hn : 0 < n) (pass : Works J n c) : Occurs J n c := by
  obtain ⟨a,p,_,f⟩ := universal hn J
  obtain ⟨x,h,k⟩ := f c
  obtain ⟨e,_,ok,_,clean⟩ := realizeClean k pass 0 0
  exact ⟨a,p,x,e,by have := h.1.1; omega,h.2.1,ok,h.2.2,clean⟩

theorem criterion (hj : 3 ≤ J) (hn : J ≤ n) :
    Occurs J n c ↔ Works J n c :=
  ⟨necessary hj hn, sufficient (by omega)⟩

theorem sevenPowers {m : ℕ} {f : Paired.Bits} (hf : Paired.Padded f m)
    (hn : 0 < n) : Occurs 6 n (8 * Paired.value f m) := by
  obtain ⟨w,y,hw⟩ := Paired.seven hf
  exact sufficient hn ⟨w,y,fun j hj => of_word (hw j hj) n⟩

end Erdos406Runs.Intervals
