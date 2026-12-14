module

public import Lower

@[expose] public section

namespace Multiplicity
open Filter

variable {p h b e j : ℕ} [hp : Fact p.Prime] {α C : ℝ}

theorem val_distance (hh : 0 < h) (hne : h ≠ p^e) (hsm : h < 2 * p^e) :
    ∃ d : ℕ, (d:ℝ) = |(h:ℝ)-↑(p^e:ℕ)| ∧ padicValNat p h ≤ padicValNat p d := by
  have hd : p^padicValNat p h ∣ h := pow_padicValNat_dvd
  have he : padicValNat p h ≤ e := by
    by_contra! hn
    have h1 := Nat.le_of_dvd hh ((pow_dvd_pow p hn : p^(e+1) ∣ p^padicValNat p h).trans hd)
    rw [pow_succ] at h1
    have h2 := Nat.mul_le_mul_left (p^e) hp.out.two_le
    omega
  have hdp := pow_dvd_pow p he
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨p^e-h,?_,(padicValNat_dvd_iff_le (by omega)).mp (Nat.dvd_sub hdp hd)⟩
    rw [Nat.cast_sub hlt.le, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hlt.le))]
    ring
  · refine ⟨h-p^e,?_,(padicValNat_dvd_iff_le (by omega)).mp (Nat.dvd_sub hd hdp)⟩
    rw [Nat.cast_sub hgt.le, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hgt.le))]

/-- The indices p^e and p^e+b are separated by b. The only other
case requiring a valuation estimate is 0 < h < 2p^e. -/
theorem offset_max (ha : 0 < α) (hcap : ∀ u : ℕ, gain p α u ≤ (u:ℝ)/4 + C)
    (hb : 2*C ≤ (b:ℝ)) (he : 2*(b:ℝ) ≤ (e:ℝ)/α) (hlarge : 4*(b:ℝ) ≤ ↑(p^e:ℕ)) :
    IsGreatest (scores p α (p^e+b)) ((e:ℝ)/α - b) := by
  have hp0 := pow_pos hp.out.pos e
  refine ⟨⟨p^e,hp0,?_⟩,?_⟩
  · change (padicValNat p (p^e):ℝ)/α - |(↑(p^e:ℕ):ℝ) - ↑(p^e+b:ℕ)| = _
    rw [padicValNat.prime_pow, Nat.cast_add, sub_add_cancel_left, abs_neg, Nat.abs_cast]
  rintro _ ⟨h,hh,rfl⟩
  change gain p α h - |(h:ℝ)-↑(p^e+b:ℕ)| ≤ _
  rw [Nat.cast_add]
  by_cases heq : h = p^e
  · subst h
    rw [gain, padicValNat.prime_pow, sub_add_cancel_left, abs_neg, Nat.abs_cast]
  rcases lt_or_ge h (2 * p^e) with hlt | hge
  · obtain ⟨d,hd,hv⟩ := val_distance hh heq hlt
    have hd1 : gain p α h ≤ gain p α d :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hv) ha.le
    have hd2 : (d:ℝ) ≤ |(h:ℝ)-(↑(p^e:ℕ)+b)|+b := by
      rw [hd]
      have hh' := abs_add_le ((h:ℝ)-(↑(p^e:ℕ)+b)) b
      rw [← sub_sub, sub_add_cancel, Nat.abs_cast] at hh'
      rwa [← sub_sub]
    linarith [hcap d, abs_nonneg ((h:ℝ)-(↑(p^e:ℕ)+b)), Nat.cast_nonneg (α := ℝ) b]
  · have hh' : 2*(↑(p^e:ℕ):ℝ) ≤ h := by exact_mod_cast hge
    linarith [hcap h, le_abs_self ((h:ℝ)-(↑(p^e:ℕ)+b)), Nat.cast_nonneg (α := ℝ) b]

theorem offset_cost (p : ℕ) [hp : Fact p.Prime] (l : ℕ) (hej : j ≤ e) (hl : l+1 ≤ p^j) :
    e + j ≤ cost p (lowDegrees (l+1) (p^j)) (p^e+p^j) := by
  have hp0 := hp.out.pos
  let m := p^e + p^j
  have hv : j ≤ padicValNat p m :=
    (padicValNat_dvd_iff_le (by unfold m; positivity)).mp (dvd_add (pow_dvd_pow p hej) dvd_rfl)
  unfold cost
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [lowDegrees, Fin.cons_zero, Fin.cons_succ, max_eq_left hl, Nat.add_sub_cancel,
    padicValNat.prime_pow, Fin.val_zero, Nat.sub_zero]
  exact Nat.add_le_add_left (hv.trans (Nat.le_add_right _ _)) _

end Multiplicity
