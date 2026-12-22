module

public import classify.Single

@[expose] public section

noncomputable section
namespace PiSmall
open PiIntegral Polynomial

def delta (a : ℕ) := a*(a-1)*(a-2)*(a-3)
def factor (n a : ℕ) := (n-1)*(n-2) + 5*(a-2)*(a-3) - 4*(n-1)*(a-3)

theorem factor_cast (a b : ℕ) :
    (factor (a+4+b) (a+4) : ℝ) = (a+b+3:ℝ)*(a+b+2)+5*(a+2)*(a+1)-4*(a+b+3)*(a+1) := by
  unfold factor
  rw [show a+4+b-1=a+b+3 by omega, show a+4+b-2=a+b+2 by omega,
    show a+4-2=a+2 by omega, show a+4-3=a+1 by omega]
  have h : 4*(a+b+3)*(a+1) ≤ (a+b+3)*(a+b+2) + 5*(a+2)*(a+1) := by
    nlinarith [sq_nonneg ((a:ℤ)-b)]
  rw [Nat.cast_sub h]
  push_cast
  rfl

theorem delta_cast (a : ℕ) :
    (delta (a+4) : ℝ) = (a+4:ℝ)*(a+3)*(a+2)*(a+1) := by
  unfold delta
  rw [show a+4-1=a+3 by omega, show a+4-2=a+2 by omega, show a+4-3=a+1 by omega]
  push_cast
  rfl

theorem jump (a b : ℕ) :
    ((a+b+3).factorial:ℝ) * (J a (b+4) + 4 * J (a+4) b) =
       (a.factorial:ℝ)*b.factorial*factor (a+4+b) (a+4) := by
  have h0 := J_A a b
  have h1 := J_A (a+1) b
  have h2 := J_A (a+2) b
  rw [show a+1+b+1 = a+b+2 by omega] at h1
  rw [show a+2+b+1 = a+b+3 by omega] at h2
  rw [factor_cast, show b+4=b+1+1+1+1 by omega]
  simp only [J_B, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h0 h1 h2 ⊢
  linear_combination ((a:ℝ)+b+3)*(a+b+2)*h0 - 4*(a+b+3:ℝ)*h1 + 5*h2

theorem scale_step {a b m y y' : ℕ} (hy : Scale m (a+4) b y)
    (hy' : y' * delta (a+4) = y*(b+1)*(b+2)*(b+3)*(b+4)) :
    Scale m a (b+4) y' := by
  have he : (y':ℝ) * delta (a+4) = y*(b+1:ℝ)*(b+2)*(b+3)*(b+4) := by exact_mod_cast hy'
  rw [delta_cast] at he
  unfold Scale at hy ⊢
  rw [show a+(b+4)+1=a+4+b+1 by omega]
  have hf : ((a+4).factorial:ℝ) = (a+4:ℝ)*(a+3)*(a+2)*(a+1)*a.factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have hg : ((b+4).factorial:ℝ) = (b+4:ℝ)*(b+3)*(b+2)*(b+1)*b.factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  rw [hf] at hy
  rw [hg]
  apply mul_right_cancel₀ (by positivity : (a+4:ℝ)*(a+3)*(a+2)*(a+1) ≠ 0)
  linear_combination ((a+4+b+1).factorial : ℝ)*he + (b+1:ℝ)*(b+2)*(b+3)*(b+4)*hy

theorem jump_scaled {a b m y j : ℕ} (hy : Scale m (a+4) b y)
    (hj : j * delta (a+4) = y*(a+4+b+1)*(a+4+b)*factor (a+4+b) (a+4)) :
    (j:ℝ) = m * (J a (b+4) + 4 * J (a+4) b) := by
  have he : (j:ℝ)*delta (a+4) = y*(a+4+b+1:ℝ)*(a+4+b)*factor (a+4+b) (a+4) := by exact_mod_cast hj
  have hn : ((a+4+b+1).factorial : ℝ) =
      (a+4+b+1:ℝ)*(a+4+b)*(a+b+3).factorial := by
    rw [show a+4+b+1=a+b+3+1+1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have hf : ((a+4).factorial:ℝ) = (delta (a+4) : ℝ) * a.factorial := by
    rw [delta_cast, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  unfold Scale at hy
  rw [hf, hn] at hy
  have hpos : (0:ℝ) < delta (a+4) := by rw [delta_cast]; positivity
  have hfpos : (0:ℝ) < (a+b+3).factorial := by exact_mod_cast Nat.factorial_pos _
  apply mul_right_cancel₀ (mul_pos hpos hfpos).ne'
  linear_combination ((a+b+3).factorial : ℝ)*he + (factor (a+4+b) (a+4):ℝ)*hy -
    (m:ℝ)*delta (a+4)*jump a b

theorem valid_step {a b m y j : ℕ} {t : ℤ} (hv : Valid m (a+4) b t)
    (hy : Scale m (a+4) b y)
    (hj : j * delta (a+4) = y*(a+4+b+1)*(a+4+b)*factor (a+4+b) (a+4)) :
    Valid m a (b+4) ((j:ℤ)-4*t) := by
  obtain ⟨S,c,hs,ht⟩ := hv
  refine ⟨X^a * (1-X)^b * (1-4*X+5*X^2) - 4*S,-4*c,?_,?_⟩
  · rw [map_mul, map_neg, map_ofNat, pow_add]
    rw [pow_add] at hs
    linear_combination -4*hs
  · push_cast
    rw [ht, jump_scaled hy hj]
    ring

end PiSmall
