module

public import IndexChargeWindow

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass
namespace FibFrame

theorem IndexFamily.coeff_bound (f : IndexFamily) :
    (4 ≤ f.left ∧ f.left ≤ 24) ∧ (6 ≤ f.right ∧ f.right ≤ 24) := by cases f <;> decide

theorem IndexFamily.same_endpoint {f g : IndexFamily} {w : ℤ}
    (h : f.left=g.left ∨ f.right=g.right) (hf : f.parity w) (hg : g.parity w) : f=g := by
  cases f <;> cases g <;> norm_num [IndexFamily.left,IndexFamily.right] at h <;>
    simp only [IndexFamily.parity] at hf hg <;> first | rfl | omega

namespace Gates

theorem indexChargeCell_near (f g : IndexFamily) (d : ℕ) (hd : 0 < d)
    (w v : ℤ) (hw : f.parity w) (hv : g.parity v)
    (he : f.chargeCell d w = g.chargeCell d v) :
    -(2*(d:ℤ)) < w-v ∧ w-v < 2*d ∧ (w=v → f=g) := by
  have hLR := f.left_lt_right d hd
  have hGR := g.left_lt_right d hd
  have hSpan : indexSpan (f.chargeCell d w) = indexSpan (g.chargeCell d v) :=
    congrArg indexSpan he
  have hSign : (f.chargeCell d w).1.positive = (g.chargeCell d v).1.positive :=
    congrArg (fun b : Cell => b.1.positive) he
  unfold IndexFamily.chargeCell at hSpan hSign
  have hRel : 12*(w-v)=(f.left-g.left)*d ∨ 12*(w-v)=(f.right-g.right)*d := by
    split at hSpan <;> rename_i hf <;> split at hSpan <;> rename_i hg
    · rw [indexSpan_negCell f d w hf hw,indexSpan_negCell g d v hg hv] at hSpan
      exact Or.inr (by linear_combination -hSpan)
    · simp [hf,hg,IndexFamily.posCell_sign,IndexFamily.negCell_sign] at hSign
    · simp [hf,hg,IndexFamily.posCell_sign,IndexFamily.negCell_sign] at hSign
    · rw [indexSpan_posCell f d w (by omega),indexSpan_posCell g d v (by omega)] at hSpan
      exact Or.inl (by linear_combination hSpan)
  have hb := f.coeff_bound
  have hb' := g.coeff_bound
  have hh (a b : ℤ) (ha : 4 ≤ a) (ha' : a ≤ 24) (hb : 4 ≤ b) (hb' : b ≤ 24)
      (he : 12*(w-v)=(a-b)*d) : -(2*(d:ℤ)) < w-v ∧ w-v < 2*d := by
    have hl := mul_le_mul_of_nonneg_right (show -20 ≤ a-b by omega) (show 0 ≤ (d:ℤ) by omega)
    have hu := mul_le_mul_of_nonneg_right (show a-b ≤ 20 by omega) (show 0 ≤ (d:ℤ) by omega)
    omega
  obtain ⟨h₁,h₂⟩ := hRel.elim (hh f.left g.left hb.1.1 hb.1.2 hb'.1.1 hb'.1.2)
    (hh f.right g.right (by omega) hb.2.2 (by omega) hb'.2.2)
  refine ⟨h₁,h₂,?_⟩
  intro hWV
  subst v
  apply IndexFamily.same_endpoint _ hw hv
  rcases hRel with h|h
  · left
    rw [sub_self,mul_zero,eq_comm,mul_eq_zero] at h
    exact sub_eq_zero.mp (h.resolve_right (by exact_mod_cast hd.ne'))
  · right
    rw [sub_self,mul_zero,eq_comm,mul_eq_zero] at h
    exact sub_eq_zero.mp (h.resolve_right (by exact_mod_cast hd.ne'))

end Gates
end FibFrame
