module

public import IndexChargeGeometry

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates

def indexExpectedCell (f : IndexFamily) (d : ℕ) (w : ℤ) (pos : Bool) : Cell :=
  if pos then f.posCell d w else f.negCell d w

def indexExceptionCell (d : ℕ) (w : ℤ) : Cell :=
  (.onePos,((w-2*(d:ℤ))/2).toNat)

variable {p e d : ℕ}

theorem indexEarlier_classification (f : IndexFamily) (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hw : f.parity w) (hs : f.signOK s) (m : Mode) (r : ℕ)
    (hr : allowed m r)
    (hl : f.left*d-400 ≤ indexGateCenter m r w)
    (hu : indexGateCenter m r w ≤ f.right*d+400) :
    IsUnit (indexEval p e d (w,s) (poly m r)) ∨
      (m,r) = indexExpectedCell f d w m.positive ∨ f = .fifth ∧ (m,r) = indexExceptionCell d w := by
  by_cases hRank : (2*(d:ℤ)) ∣ indexGateNumerator m r w
  · obtain ⟨l,hlr⟩ := hRank
    have hK : m.slope=1 ∨ m.slope=2 ∨ m.slope=6 ∨ m.slope=8 := by
      cases m <;> norm_num [Mode.slope]
    have hc := indexGateCenter_eq m r d w l hlr
    have hL := f.band_slot hK d l hd (hc ▸ hl) (hc ▸ hu)
    have hR := hr.1
    clear hc hu hl hK
    cases f <;> cases m <;> norm_num [IndexFamily.atLayer,Mode.slope] at hL
    all_goals
      norm_num [indexGateNumerator,Mode.positive,Mode.slope] at hlr
      simp only [IndexFamily.parity] at hw
    all_goals try subst l
    case firstEven.sixPos => exact Or.inr (Or.inl (Prod.ext rfl (by change r = (3*w-(d:ℤ)).toNat; omega)))
    case firstOdd.sixPos => exact Or.inr (Or.inl (Prod.ext rfl (by change r = (3*w-(d:ℤ)).toNat; omega)))
    case firstEven.eightNeg => exact Or.inr (Or.inl (Prod.ext rfl (by change r = (2*(d:ℤ)-4*w).toNat; omega)))
    case firstOdd.eightNeg => exact Or.inr (Or.inl (Prod.ext rfl (by change r = (2*(d:ℤ)-4*w).toNat; omega)))
    case firstEven.eightPos => exact Or.inl (indexExclude_eightPos h w 2 s r hR (by omega) (Or.inl rfl) (by omega))
    case firstOdd.eightPos => exact Or.inl (indexExclude_eightPos h w 2 s r hR (by omega) (Or.inl rfl) (by omega))
    case firstEven.sixNeg => exact Or.inl (indexExclude_sixNeg_first h w s r hr (by omega))
    case firstOdd.sixNeg => exact Or.inl (indexExclude_sixNeg_first h w s r hr (by omega))
    case firstEven.sixOther => exact Or.inl (indexExclude_sixOther_first h w s r hr (by omega))
    case firstOdd.sixOther => exact Or.inl (indexExclude_sixOther_first h w s r hr (by omega))
    case third.sixPos => exact Or.inr (Or.inl (Prod.ext rfl (by change r = (3*w-4*(d:ℤ)).toNat; omega)))
    case third.eightNeg => exact Or.inr (Or.inl (Prod.ext rfl (by change r = (6*(d:ℤ)-4*w).toNat; omega)))
    case third.eightPos => exact Or.inl (indexExclude_eightPos h w 6 s r hR (by omega) (Or.inr (Or.inl rfl)) (by omega))
    case third.sixNeg =>
      have h₄ : 4 ∣ r := hr.2
      omega
    case third.sixOther =>
      have h₂ : 2 ∣ r := hr.2
      omega
    case fourth.eightPos => exact Or.inr (Or.inl (Prod.ext rfl (by change r = (4*w-5*(d:ℤ)).toNat; omega)))
    case fourth.sixNeg => exact Or.inr (Or.inl (Prod.ext rfl (by change r = (4*(d:ℤ)-3*w).toNat; omega)))
    case fourth.eightNeg => exact Or.inl (indexExclude_eightNeg h w 5 s r hr (Or.inl rfl) (by omega))
    case fourth.sixPos => exact Or.inl (indexExclude_sixPos h w 4 s r hR (by omega) (Or.inl rfl) (by omega))
    case fourth.sixOther =>
      have hh := hs rfl
      subst s
      exact Or.inl (indexExclude_sixOther_fourth h w r hr (by omega) hw)
    case fifth.eightPos =>
      rcases hL with rfl|rfl
      · exact Or.inr (Or.inl (Prod.ext rfl (by change r = (4*w-7*(d:ℤ)).toNat; omega)))
      · exact Or.inl (indexExclude_eightPos h w 8 s r hR (by omega) (Or.inr (Or.inr rfl)) (by omega))
    case fifth.eightNeg =>
      rcases hL with rfl|rfl
      · exact Or.inl (indexExclude_eightNeg h w 7 s r hr (Or.inr rfl) (by omega))
      · have h₁ : r = (8*(d:ℤ)-4*w).toNat := by omega
        have h₂ : 4 ∣ r := by omega
        refine Or.inl (indexEval_unit_of_parent_power w s hr 1 ?_)
        rw [indexParentEval h]
        simp only [pow_one,indexParentDegree,Mode.slope,split,minus,h₂,ite_true,decide_true,
          Mode.positive,Bool.false_eq_true,ite_false,Nat.reduceMul,Nat.reduceDiv]
        rw [show (4:ℕ)=2*2 by decide,indexPoint_power_even]
        apply indexZPower_sub_unit h
        apply indexNoRankBetween d 2 _ (by omega) <;> omega
    case fifth.sixPos => exact Or.inl (indexExclude_sixPos h w 6 s r hR (by omega) (Or.inr rfl) (by omega))
    case fifth.sixNeg => exact Or.inl (indexExclude_sixNeg_fifth h (by omega) w s r hr (by omega))
    case fifth.sixOther => exact Or.inl (indexExclude_sixOther_fifth h (by omega) w s r hr (by omega))
    case fifth.twoPos => exact Or.inl (indexExclude_twoPos h w s r hr (by omega))
    case fifth.oneNeg => exact Or.inr (Or.inl (Prod.ext rfl (by change r = ((2*(d:ℤ)-w)/2).toNat; omega)))
    case fifth.onePos => exact Or.inr (Or.inr ⟨rfl,Prod.ext rfl (by change r = ((w-2*(d:ℤ))/2).toNat; omega)⟩)
  · exact Or.inl (indexEval_unit_of_not_rank h _ hr hRank)

theorem indexSelected_pos_root (f : IndexFamily) (h : IndexRootParameters p e d)
    (w : ℤ) (s : Bool) (hw : f.parity w) (hl : f.left*d < 12*w) :
    indexEval p e d (w,s) (indexGate (f.posCell d w)) = 0 := by
  have he := f.posRem_pos d w hl
  have hN : (((f.posRem d w).toNat:ℕ):ℤ) = f.posRem d w := Int.toNat_of_nonneg he.le
  have hr : 0 < (f.posRem d w).toNat := by omega
  cases f
  · change 0 < (3*w-(d:ℤ)).toNat at hr
    change (((3*w-(d:ℤ)).toNat:ℕ):ℤ) = 3*w-(d:ℤ) at hN
    change indexEval p e d (w,s) (poly .sixPos (3*w-(d:ℤ)).toNat) = 0
    exact indexCharge_sixPos h w s _ hr (Or.inl hN)
  · change 0 < (3*w-(d:ℤ)).toNat at hr
    change (((3*w-(d:ℤ)).toNat:ℕ):ℤ) = 3*w-(d:ℤ) at hN
    change indexEval p e d (w,s) (poly .sixPos (3*w-(d:ℤ)).toNat) = 0
    exact indexCharge_sixPos h w s _ hr (Or.inl hN)
  · change 0 < (3*w-4*(d:ℤ)).toNat at hr
    change (((3*w-4*(d:ℤ)).toNat:ℕ):ℤ) = 3*w-4*(d:ℤ) at hN
    change indexEval p e d (w,s) (poly .sixPos (3*w-4*(d:ℤ)).toNat) = 0
    change w%2=1 at hw
    exact indexCharge_sixPos h w s _ hr (Or.inr ⟨hN,hw⟩)
  · change 0 < (4*w-5*(d:ℤ)).toNat at hr
    change (((4*w-5*(d:ℤ)).toNat:ℕ):ℤ) = 4*w-5*(d:ℤ) at hN
    change indexEval p e d (w,s) (poly .eightPos (4*w-5*(d:ℤ)).toNat) = 0
    exact indexCharge_eightPos h w s _ hr (Or.inl hN)
  · change 0 < (4*w-7*(d:ℤ)).toNat at hr
    change (((4*w-7*(d:ℤ)).toNat:ℕ):ℤ) = 4*w-7*(d:ℤ) at hN
    change indexEval p e d (w,s) (poly .eightPos (4*w-7*(d:ℤ)).toNat) = 0
    exact indexCharge_eightPos h w s _ hr (Or.inr hN)

theorem indexSelected_neg_root (f : IndexFamily) (h : IndexRootParameters p e d)
    (w : ℤ) (s : Bool) (hw : f.parity w) (hs : f.signOK s) (hl : 12*w < f.right*d) :
    indexEval p e d (w,s) (indexGate (f.negCell d w)) = 0 := by
  have he := f.negRem_pos d w hl hw
  have hN : (((f.negRem d w).toNat:ℕ):ℤ) = f.negRem d w := Int.toNat_of_nonneg he.le
  have hr : 0 < (f.negRem d w).toNat := by omega
  cases f
  · change 0 < (2*(d:ℤ)-4*w).toNat at hr
    change (((2*(d:ℤ)-4*w).toNat:ℕ):ℤ) = 2*(d:ℤ)-4*w at hN
    change indexEval p e d (w,s) (poly .eightNeg (2*(d:ℤ)-4*w).toNat) = 0
    exact indexCharge_eightNeg h w s _ hr (Or.inl hN)
  · change 0 < (2*(d:ℤ)-4*w).toNat at hr
    change (((2*(d:ℤ)-4*w).toNat:ℕ):ℤ) = 2*(d:ℤ)-4*w at hN
    change indexEval p e d (w,s) (poly .eightNeg (2*(d:ℤ)-4*w).toNat) = 0
    exact indexCharge_eightNeg h w s _ hr (Or.inl hN)
  · change 0 < (6*(d:ℤ)-4*w).toNat at hr
    change (((6*(d:ℤ)-4*w).toNat:ℕ):ℤ) = 6*(d:ℤ)-4*w at hN
    change indexEval p e d (w,s) (poly .eightNeg (6*(d:ℤ)-4*w).toNat) = 0
    exact indexCharge_eightNeg h w s _ hr (Or.inr hN)
  · change 0 < (4*(d:ℤ)-3*w).toNat at hr
    change (((4*(d:ℤ)-3*w).toNat:ℕ):ℤ) = 4*(d:ℤ)-3*w at hN
    change indexEval p e d (w,s) (poly .sixNeg (4*(d:ℤ)-3*w).toNat) = 0
    have hsgn : s = true := hs rfl
    subst s
    exact indexCharge_sixNeg h w _ hr (by omega) hw
  · change 0 < ((2*(d:ℤ)-w)/2).toNat at hr
    change ((((2*(d:ℤ)-w)/2).toNat:ℕ):ℤ) = (2*(d:ℤ)-w)/2 at hN
    change indexEval p e d (w,s) (poly .oneNeg ((2*(d:ℤ)-w)/2).toNat) = 0
    change w%2=0 at hw
    apply indexCharge_one h w s _ hr false
    simp only [Bool.false_eq_true,ite_false]
    omega

end FibFrame.Gates
