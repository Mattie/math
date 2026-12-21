module

public import IndexResidue
public import IndexRankRanges

@[expose] public section

namespace FibFrame
variable {S E : Type*} [CommRing S] [Field E]

theorem indexUnitDifference (g : S →+* E) [IsLocalHom g] (z : Sˣ) (d : ℕ)
    (h : orderOf (z.map g.toMonoidHom) = 2*d)
    (a b : ℤ) (hn : ¬ (2*(d : ℤ)) ∣ a-b) :
    IsUnit ((↑(z^a) : S) - ↑(z^b)) := by
  apply isUnit_of_map_unit g
  apply isUnit_iff_ne_zero.mpr
  intro h0
  rw [map_sub, sub_eq_zero] at h0
  have he : (z.map g.toMonoidHom)^a = (z.map g.toMonoidHom)^b := by
    apply Units.ext
    rw [← map_zpow, ← map_zpow]
    exact h0
  apply hn
  rw [← Nat.cast_two, ← Nat.cast_mul, ← h, orderOf_dvd_iff_zpow_eq_one,
    zpow_sub, he, mul_inv_cancel]

/-- The explicit four primitive scalar factors are units away from the
nearby slope coincidences. w is twice the local label, and z^d = -1. -/
theorem indexCommonFactor_units (g : S →+* E) [IsLocalHom g] (z x : Sˣ) (d : ℕ) (w : ℤ)
    (hz : orderOf (z.map g.toMonoidHom) = 2*d)
    (hneg : z^d=(-1 : Sˣ)) (hx : x^(2 : ℤ)=z^(- (w : ℤ)))
    (h₁ : ¬ (2*(d : ℤ)) ∣ (-2*w-2)) (h₃ : ¬ (2*(d : ℤ)) ∣ (-2*w-6))
    (h₄ : ¬ (2*(d : ℤ)) ∣ (-w-((d : ℤ)+2))) (h₅ : ¬ (2*(d : ℤ)) ∣ (-w-((d : ℤ)+4))) :
    IsUnit
      (((x : S)^4 - (z : S)^2)*((x : S)^4 - (z : S)^6)*
        ((x : S)^2+(z : S)^2)*((x : S)^2+(z : S)^4)) := by
  have hx' : (↑(z ^ (-w)) : S) = (x : S)^2 := by
    rw [← hx]
    rfl
  have hx'' : (↑(z ^ (-2*w)) : S) = (x : S)^4 := by
    rw [show -2*w=(-w)*((2 : ℕ) : ℤ) by ring, zpow_mul, zpow_natCast,
      Units.val_pow_eq_pow_val, hx', ← pow_mul]
  have hz₂ (n : ℕ) :
      (↑(z^((d : ℤ)+n)) : S) = -(z : S)^n := by
    rw [zpow_add, zpow_natCast, zpow_natCast, hneg]
    simp
  have ha := indexUnitDifference g z d hz (-2*w) 2 h₁
  have hb := indexUnitDifference g z d hz (-2*w) 6 h₃
  have hc := indexUnitDifference g z d hz (-w) ((d : ℤ)+2) h₄
  have he := indexUnitDifference g z d hz (-w) ((d : ℤ)+4) h₅
  rw [hx''] at ha hb
  change IsUnit ((↑(z^(-w)) : S)-↑(z^((d : ℤ)+(↑(2 : ℕ) : ℤ)))) at hc
  rw [hx', hz₂ 2, sub_neg_eq_add] at hc
  change IsUnit ((↑(z^(-w)) : S)-↑(z^((d : ℤ)+(↑(4 : ℕ) : ℤ)))) at he
  rw [hx', hz₂ 4, sub_neg_eq_add] at he
  rw [show (2 : ℤ)=(↑(2 : ℕ) : ℤ) by rfl,zpow_natCast,Units.val_pow_eq_pow_val] at ha
  rw [show (6 : ℤ)=(↑(6 : ℕ) : ℤ) by rfl,zpow_natCast,Units.val_pow_eq_pow_val] at hb
  exact (((ha.mul hb).mul hc).mul he)

end FibFrame
