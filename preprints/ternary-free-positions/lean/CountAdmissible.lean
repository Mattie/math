module

public import CountRule
public import Projection

@[expose] public section

/-! Counting the coefficient prefixes that admit a sign-compatible lift. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long
open Paired.Balanced

private theorem cancel_sixteen {L : ℕ} {x y : ℤ}
    (h : 16*x ≡ 16*y [ZMOD (3:ℤ)^L]) : x ≡ y [ZMOD (3:ℤ)^L] := by
  obtain ⟨v, _, _, hv⟩ := inverseEight 1 L
  obtain ⟨u, _, _, hu⟩ := inverseTwo v L
  have hunit : 16*u ≡ 1 [ZMOD (3:ℤ)^L] := by
    rw [show 16*u = 8*(2*u) by ring]
    exact (hu.mul_left 8).trans hv
  have hm : (16*u)*x ≡ (16*u)*y [ZMOD (3:ℤ)^L] := by
    convert h.mul_left u using 1 <;> ring
  have hx : (16*u)*x ≡ x [ZMOD (3:ℤ)^L] := by simpa using hunit.mul_right x
  have hy : (16*u)*y ≡ y [ZMOD (3:ℤ)^L] := by simpa using hunit.mul_right y
  exact hx.symm.trans (hm.trans hy)

theorem card_admissible (L : ℕ) :
    Nat.card {c : Fin (3^L) // Admissible L (c.val : ℤ)} =
      (2^((L+1)/2+1)-1) * (2^(L/2+1)-1) := by
  let mulRes (q : Fin (3^L)) : Fin (3^L) :=
    ⟨(16*q.val) % (3^L), Nat.mod_lt _ (by positivity)⟩
  have hm (q : Fin (3^L)) :
      16*(q.val : ℤ) ≡ ((mulRes q).val : ℤ) [ZMOD (3:ℤ)^L] := by
    change 16*(q.val : ℤ) ≡ (((16*q.val) % (3^L) : ℕ) : ℤ) [ZMOD (3:ℤ)^L]
    exact_mod_cast (Nat.mod_modEq (16*q.val) (3^L)).symm
  have hinj : Function.Injective mulRes := by
    intro x y h
    have hx := hm x
    rw [h] at hx
    have hc := cancel_sixteen (hx.trans (hm y).symm)
    change (x.val : ℤ) % (3:ℤ)^L = (y.val : ℤ) % (3:ℤ)^L at hc
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast x.isLt),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast y.isLt)] at hc
    apply Fin.ext
    exact_mod_cast hc
  let e := Equiv.ofBijective mulRes ((Nat.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)
  have he (q : Fin (3^L)) : SignRule L (q.val : ℤ) ↔ Admissible L ((e q).val : ℤ) := by
    change SignRule L (q.val : ℤ) ↔ Admissible L ((mulRes q).val : ℤ)
    constructor
    · intro h
      exact ⟨q.val, hm q, h⟩
    · rintro ⟨z, hz, hs⟩ i hi j hj hp
      have hc := cancel_sixteen (hz.trans (hm q).symm)
      rw [← sdigit_equiv hc hi, ← sdigit_equiv hc hj]
      exact hs i hi j hj hp
  exact (Nat.card_congr (e.subtypeEquiv he)).symm.trans (card_signRule L)

end Erdos406Runs.Intervals.Long
