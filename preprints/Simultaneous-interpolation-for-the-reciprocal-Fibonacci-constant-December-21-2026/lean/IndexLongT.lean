module

public import IndexDual
public import IndexStride

@[expose] public section

namespace FibFrame
variable {R : Type*} [CommRing R]

/-- The t-matrix after specializing at a zero of the a-factor. -/
def indexTLineStep (A s y z : R) : Block R :=
  ⟨0,y,-s*A*z,A*y+s*z⟩

theorem indexTLineStep_line (A s y z c : R) :
    (indexTLineStep A s y z).act (c,c*A) = (y*A*c,y*A*c*A) := by
  apply Prod.ext <;> simp [indexTLineStep,Block.act] <;> ring

theorem indexTLineStep_into (A s y : R) (v : R × R) :
    (indexTLineStep A s y 0).act v = (y*v.2,y*v.2*A) := by
  apply Prod.ext <;> simp [indexTLineStep,Block.act]; ring

theorem indexTLineStep_kills (A s z c : R) :
    (indexTLineStep A s 0 z).act (c,c*A) = 0 := by
  rw [indexTLineStep_line]
  simp

theorem indexBlock_eq_zero_of_forall_act_zero (M : Block R)
    (h : ∀ v, M.act v = 0) : M = indexZeroBlock := by
  have h₁ := h (1,0)
  have h₂ := h (0,1)
  apply Block.ext_parts
  · simpa [Block.act,indexZeroBlock] using congrArg Prod.fst h₁
  · simpa [Block.act,indexZeroBlock] using congrArg Prod.fst h₂
  · simpa [Block.act,indexZeroBlock] using congrArg Prod.snd h₁
  · simpa [Block.act,indexZeroBlock] using congrArg Prod.snd h₂

theorem indexTLineProduct_line (A : R) (s y z : ℕ → R) (n : ℕ) (c : R) :
    ∃ d : R, (indexBlockProduct (fun k => indexTLineStep A (s k) (y k) (z k)) n).act (c,c*A) =
      (d,d*A) := by
  induction n with
  | zero => exact ⟨c,by simp [indexBlockProduct]⟩
  | succ n ih =>
    obtain ⟨d,hd⟩ := ih
    exact ⟨y n*A*d,by rw [indexBlockProduct,Block.act_mul,hd,indexTLineStep_line]⟩

/-- After one step lands in the invariant line, an arbitrary number of
regular t-steps may intervene before the step that annihilates it. -/
theorem indexTLineProduct_zero (A s₁ s₂ y₁ z₂ : R) (s y z : ℕ → R) (n : ℕ) :
    ((indexTLineStep A s₂ 0 z₂).mul
      ((indexBlockProduct (fun k => indexTLineStep A (s k) (y k) (z k)) n).mul
        (indexTLineStep A s₁ y₁ 0))) = indexZeroBlock := by
  apply indexBlock_eq_zero_of_forall_act_zero
  intro v
  rw [Block.act_mul,Block.act_mul,indexTLineStep_into]
  obtain ⟨d,hd⟩ := indexTLineProduct_line A s y z n (y₁*v.2)
  rw [hd,indexTLineStep_kills]


theorem indexTLineProduct_zero_between (A : R) (s y z : ℕ → R) (n p q : ℕ)
    (hqp : q < p) (hpn : p < n) (hq : z q = 0) (hp : y p = 0) :
    indexBlockProduct (fun k => indexTLineStep A (s k) (y k) (z k)) n = indexZeroBlock := by
  apply indexBlock_eq_zero_of_forall_act_zero
  intro v
  let M := fun k => indexTLineStep A (s k) (y k) (z k)
  have H (j : ℕ) : ∃ d, (indexBlockProduct M (q+1+j)).act v = (d,d*A) := by
    induction j with
    | zero =>
      rw [Nat.add_zero,indexBlockProduct,Block.act_mul]
      have hM : M q = indexTLineStep A (s q) (y q) 0 := by simp [M,hq]
      rw [hM,indexTLineStep_into]
      exact ⟨_,rfl⟩
    | succ j ih =>
      obtain ⟨d,hd⟩ := ih
      rw [show q+1+(j+1)=q+1+j+1 by omega,indexBlockProduct,Block.act_mul,hd]
      change ∃ d', (indexTLineStep A (s _) (y _) (z _)).act (d,d*A) = (d',d'*A)
      rw [indexTLineStep_line]
      exact ⟨_,rfl⟩
  obtain ⟨d,hd⟩ := H (p-(q+1))
  rw [show q+1+(p-(q+1))=p by omega] at hd
  have hzero : (indexBlockProduct M (p+1)).act v = 0 := by
    rw [indexBlockProduct,Block.act_mul,hd]
    have hM : M p = indexTLineStep A (s p) 0 (z p) := by simp [M,hp]
    rw [hM,indexTLineStep_kills]
  have H' (j : ℕ) : (indexBlockProduct M (p+1+j)).act v = 0 := by
    induction j with
    | zero => exact hzero
    | succ j ih =>
      rw [show p+1+(j+1)=p+1+j+1 by omega,indexBlockProduct,Block.act_mul,ih]
      simp [Block.act]
  simpa only [show p+1+(n-(p+1))=n by omega] using H' (n-(p+1))
end FibFrame
