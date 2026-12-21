module

public import IndexWalk
public import IndexWalkCompose

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureScout

namespace FibFrame
namespace IndexPath

def stepA (a h t : ℕ) : IndexPath ⟨a,h,t⟩ ⟨a+1,h,t⟩ where
  edge := indexStepA a h t
  den := 1
  identity := by
    intro u v
    rw [mul_one, show (⟨a,h,t⟩ : IndexState).frame u v = indexFrame a h t u v from rfl,
      indexFrame_stepA, ← mul_smul]
    congr 1
    simp only [IndexState.k]
    rw [fac_step a, show a+1+2*h+t+1=(a+2*h+t+1)+1 by omega, fac_step (a+2*h+t+1)]
    ring

def stepT (a h t : ℕ) : IndexPath ⟨a,h,t⟩ ⟨a,h,t+1⟩ where
  edge := indexStepT a h t
  den := 1
  identity := by
    intro u v
    rw [mul_one, show (⟨a,h,t⟩ : IndexState).frame u v = indexFrame a h t u v from rfl,
      indexFrame_stepT, ← mul_smul]
    congr 1
    simp only [IndexState.k]
    rw [show a+2*h+(t+1)+1=(a+2*h+t+1)+1 by omega, fac_step (a+2*h+t+1)]
    rw [show a+2*h+t+1+1=a+2*h+t+2 by omega, mul_assoc]

def stepFixedLA (a h t : ℕ) : IndexPath ⟨a,h,t+1⟩ ⟨a+1,h,t⟩ where
  edge := indexStepFixedLA a h (t+1)
  den := 1
  identity := by
    intro u v
    rw [mul_one, show (⟨a,h,t+1⟩ : IndexState).frame u v = indexFrame a h (t+1) u v from rfl,
      indexFrame_stepFixedLA _ _ _ (by omega), ← mul_smul, Nat.add_sub_cancel]
    congr 1
    simp only [IndexState.k]
    rw [show a+1+2*h+t+1=a+2*h+(t+1)+1 by omega, fac_step a]
    ring

def stepFixedLH (a h t : ℕ) (ha : 2 ∣ a) : IndexPath ⟨a,h,t+2⟩ ⟨a,h+1,t⟩ where
  edge := indexStepFixedLH a h t
  den := (indexBackCoeff a h t * indexBackCoeff a h (t+1))⁻¹
  identity := by
    intro u v
    change (IndexState.k ⟨a,h,t+2⟩ * _) •
      (indexStepFixedLH a h t).act (indexFrame a h (t+2) u v) =
      IndexState.k ⟨a,h+1,t⟩ • indexFrame a (h+1) t u v
    rw [indexFrame_stepFixedLH _ _ _ ha, ← mul_smul, mul_assoc, inv_mul_cancel₀, mul_one]
    · congr 1
      simp only [IndexState.k]
      rw [show a+2*(h+1)+t+1=a+2*h+(t+2)+1 by omega]
    · unfold indexBackCoeff
      exact mul_ne_zero (mul_ne_zero (e_ne _) (Fpos (by omega : 0 < a+t+1)).ne')
        (mul_ne_zero (e_ne _) (Fpos (by omega : 0 < a+(t+1)+1)).ne')


/-- Fixed-L horizontal segments keep the input time ahead by the number
of steps. The target time and height remain explicit. -/
def manyFixedLA (a h t : ℕ) (j : ℕ) :
    IndexPath ⟨a,h,t+j⟩ ⟨a+j,h,t⟩ :=
  match j with
  | 0 => start ⟨a,h,t⟩
  | j+1 =>
    (stepFixedLA a h (t+j)).trans
      (reindex rfl (by rw [show a+1+j=a+(j+1) by omega])
        (manyFixedLA (a+1) h t j))

/-- Fixed-L vertical segments lower time by two at each height step. -/
def manyFixedLH (a h t : ℕ) (ha : 2 ∣ a) (j : ℕ) :
    IndexPath ⟨a,h,t+2*j⟩ ⟨a,h+j,t⟩ :=
  match j with
  | 0 => start ⟨a,h,t⟩
  | j+1 =>
    (reindex (by rw [show t+2*j+2=t+2*(j+1) by omega]) rfl
      (stepFixedLH a h (t+2*j) ha)).trans
      (reindex rfl (by rw [show h+1+j=h+(j+1) by omega])
        (manyFixedLH a (h+1) t ha j))

def manyT (a h t : ℕ) (j : ℕ) : IndexPath ⟨a,h,t⟩ ⟨a,h,t+j⟩ :=
  match j with
  | 0 => start ⟨a,h,t⟩
  | j+1 => (manyT a h t j).trans (stepT a h (t+j))

/-- The alternative route across a rising-factor index i and a terminal
prefix-factor index j. The four segments on either side of the ordinary
a-edge keep every denominator at slope seven. -/
def crossingRoute (m r i j : ℕ) (hm : 2 ∣ m) (hi : 1 ≤ i ∧ i ≤ 12*r)
    (hj : 2 ≤ j ∧ j ≤ 16*r+1) (hmr : 14*r+2 ≤ m) :
    IndexPath ⟨6*m,m/2,m⟩ ⟨6*(m+2*r),(m+2*r)/2,m+2*r⟩ := by
  let a := 6*m
  let h := m/2
  let t₁ := m-(i-1)
  let t₂ := t₁+(j-2)
  let t₃ := t₂-(12*r-i)
  let t₄ := t₃-2*r
  let A := a+12*r
  have ha : 2 ∣ A := by dsimp [A,a]; omega
  let P₁ : IndexPath ⟨a,h,m⟩ ⟨a+(i-1),h,t₁⟩ :=
    reindex (by rw [show t₁+(i-1)=m by dsimp [t₁]; omega]) rfl (manyFixedLA a h t₁ (i-1))
  let P₂ : IndexPath ⟨a+(i-1),h,t₁⟩ ⟨a+(i-1),h,t₂⟩ :=
    manyT (a+(i-1)) h t₁ (j-2)
  let P₃ : IndexPath ⟨a+(i-1),h,t₂⟩ ⟨a+i,h,t₂⟩ :=
    reindex rfl (by rw [show a+(i-1)+1=a+i by omega]) (stepA (a+(i-1)) h t₂)
  let P₄ : IndexPath ⟨a+i,h,t₂⟩ ⟨A,h,t₃⟩ :=
    reindex (by rw [show t₃+(12*r-i)=t₂ by dsimp [t₃,t₂,t₁]; omega])
      (by rw [show a+i+(12*r-i)=A by dsimp [A]; omega]) (manyFixedLA (a+i) h t₃ (12*r-i))
  let P₅ : IndexPath ⟨A,h,t₃⟩ ⟨A,h+r,t₄⟩ :=
    reindex (by rw [show t₄+2*r=t₃ by dsimp [t₄,t₃,t₂,t₁]; omega]) rfl
      (manyFixedLH A h t₄ ha r)
  let P₆ : IndexPath ⟨A,h+r,t₄⟩ ⟨A,h+r,m+2*r⟩ :=
    reindex rfl (by rw [show t₄+(16*r+1-j)=m+2*r by dsimp [t₄,t₃,t₂,t₁]; omega])
      (manyT A (h+r) t₄ (16*r+1-j))
  exact reindex rfl
    (by rw [show 6*(m+2*r)=A by dsimp [A,a]; omega,show (m+2*r)/2=h+r by dsimp [h]; omega])
    (P₁.trans (P₂.trans (P₃.trans (P₄.trans (P₅.trans P₆)))))

end IndexPath
end FibFrame
