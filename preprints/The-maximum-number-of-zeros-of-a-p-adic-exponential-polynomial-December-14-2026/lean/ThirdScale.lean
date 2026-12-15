module

public import ThirdDigits
public import Upper

@[expose] public section

/-! Converting a weighted first maximum to integral precision. -/

namespace Expo.Third

variable {p e d n : ℕ} {ρ τ : ℝ}

/-- If an earlier coefficient is large even after multiplication by τ^k,
its index is constrained simultaneously by its distance and its digits. -/
theorem scale_cost (hp : p.Prime) (he : 1 ≤ e) (hr : 0 < ρ) (hr1 : ρ < 1)
    (ht : 0 < τ) (heq : τ ^ e = ρ ^ (p-1))
    {A B : ℝ} (ha : 0 < A) {j k : ℕ} (hj : j < d) (hk : A ≤ τ^k * B)
    (h : ρ ^ ds p j * τ ^ j * B < ρ ^ ds p d * τ ^ d * A) :
    (p-1)*(d-j+k) + e * ds p (d-j-1) ≤ (p-1)*e*Nat.clog p d := by
  have hb : 0 < B := pos_of_mul_pos_right (ha.trans_le hk) (pow_pos ht k).le
  have h' : ρ ^ ds p j * τ ^ j < ρ ^ ds p d * τ ^ (d+k) := by
    apply lt_of_mul_lt_mul_right _ hb.le
    refine h.trans_le ?_
    rw [pow_add, ← mul_assoc, mul_assoc _ (τ^k) B]
    exact mul_le_mul_of_nonneg_left hk (mul_pos (pow_pos hr _) (pow_pos ht _)).le
  have h'' := pow_lt_pow_left₀ h' (mul_pos (pow_pos hr _) (pow_pos ht _)).le
    (show e ≠ 0 by omega)
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
    Nat.mul_comm j e, Nat.mul_comm (d+k) e, pow_mul  τ, pow_mul τ, heq,
    ← pow_mul, ← pow_mul, ← pow_add, ← pow_add] at h''
  have hcost : ds p d * e + (p-1)*(d+k) < ds p j * e + (p-1)*j := by
    by_contra! hle
    exact h''.not_ge (pow_le_pow_of_le_one hr.le hr1.le hle)
  have hd := Nat.mul_le_mul_left e (complement_bound hp hj (Nat.le_pow_clog hp.one_lt d))
  have hdis : d-j+k+j = d+k := by omega
  have h₁ := congrArg ((p-1) * ·) hdis
  rw [Nat.mul_add _ _ j] at h₁
  nlinarith only [hcost,hd,h₁]

/-- W is the unused part of the budget at the earliest sufficiently large
coefficient. The variation across the initial segment is controlled by W. -/
theorem precision_cost (hp : p.Prime) {t H h W L : ℕ}
    (hh : t ≤ h) (hH : h ≤ H)
    (hW : (p-1)*t + e*ds p (H-1) + W = L) (hHW : H ≤ t+W) :
    L < (p-1)*(h+(e+1)*(W+1)) + e*ds p (h-1) := by
  have h₀ : ds p (H-1) ≤ ds p (h-1) + W := by
    have h₁ := ds_add hp (h-1) (H-1-(h-1))
    rw [Nat.add_sub_of_le (by omega)] at h₁
    exact h₁.trans (Nat.add_le_add_left ((ds_le _ _).trans (by omega)) _)
  have ha := Nat.mul_le_mul_left e h₀
  have hb := Nat.mul_le_mul_left (p-1) hh
  have hc := Nat.le_mul_of_pos_left ((e+1)*(W+1)) (Nat.sub_pos_of_lt hp.one_lt)
  nlinarith only [ha,hb,hc,hW]

end Expo.Third
