module

public import RankThree
public import Member

@[expose] public section

namespace Multiplicity
open Polynomial Real
variable {p H b k : ℕ} [Fact p.Prime] {r s L : ℝ}

theorem rotate (u : Fin 2 → (PadicComplex p)[X]) (c : Fin 2 → PadicComplex p)
    (f : (PadicComplex p)[X]) (hu : ∀ i, gn 1 (u i) ≤ 1) (hc : ∀ i, ‖c i‖ ≤ 1)
    (hs : 1 ≤ s) (hw : Last (initial (appendCol u f) : PowerSeries (PadicComplex p)) s k)
    (hf : gn 1 f = 1) (he : gn 1 (f-X^H*lin u c) < 1) :
    gn 1 (lin u c) = 1 ∧
    ∃ h : (PadicComplex p)[X], gn 1 h ≤ 1 ∧
      Last (triple (lin u c) h f : PowerSeries (PadicComplex p)) s k ∧
      gn 1 (triple (lin u c) h f) = gn 1 (initial (appendCol u f)) := by
  have hz := close_gn (he.trans_eq hf.symm)
  rw [gn_mul one_pos,gn_pow one_pos,gn_X,one_pow,one_mul,hf] at hz
  obtain ⟨_,i,hi⟩ := pick_unit hu hc hz (by rw [sub_self,gn_zero];norm_num)
  let v := Function.update u i (lin u c)
  let σ := Equiv.swap (0:Fin 2) i
  have hv : Last (initial (appendCol v f) : PowerSeries (PadicComplex p)) s k := by
    rw [show initial (appendCol v f) = _ from init_aug_update u f c i]
    exact last_constant (one_pos.trans_le hs) (norm_ne_zero_iff.mp (by rw [hi];norm_num)) hw
  refine ⟨hz,v (σ 1),?_,?_⟩
  · by_cases h : σ 1 = i
    · simp [v,h,hz]
    simp [v,h,hu]
  have e : ![lin u c,v (σ 1)] = v ∘ σ := by
    funext j;fin_cases j <;> simp [v,σ]
  rw [triple,e]
  have heq : appendCol (v ∘ σ) f =
      appendCol v f ∘ Equiv.swap (0:Fin 2).castSucc i.castSucc := by
    funext a
    cases a using Fin.lastCases with
    | last => fin_cases i <;> rfl
    | cast a =>
      by_cases h : a = 0
      · subst a;simp [σ]
      by_cases h' : a = i
      · subst a;simp [σ]
      simp [σ,Equiv.swap_apply_def,h,h']
  rw [heq,perm_norm,show v = Function.update u i (lin u c) from rfl,init_aug_update,
    gn_mul one_pos,gn_C,hi,one_mul]
  exact ⟨last_perm _ _ (one_pos.trans_le hs) hv,rfl⟩

theorem close_unit_bound {w : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hk : k+3+b ≤ H+b)
    (hw : 0 < w) (hL : L*r^b < 1)
    (hc : w*r^(k+3) ≤ r^(H+b)*max (r^b) (L*w)) : w ≤ (r^b)^2 := by
  have hl : w ≤ r^b * max (r^b) (L*w) := by
    apply le_of_mul_le_mul_right _ (pow_pos hr (k+3))
    rw [mul_right_comm (r^b),← pow_add]
    exact hc.trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr.le hr1 (by omega))
      (by positivity))
  rw [mul_max_of_nonneg _ _ (by positivity)] at hl
  rw [sq]
  apply (le_max_iff.mp hl).resolve_right
  rw [← mul_assoc,mul_comm _ L]
  exact (mul_lt_of_lt_one_left hw hL).not_ge
end Multiplicity
