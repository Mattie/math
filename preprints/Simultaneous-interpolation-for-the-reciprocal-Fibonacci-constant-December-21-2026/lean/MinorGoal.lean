module

public import MinorScore

@[expose] public section

/- Arithmetic and analytic estimates on the same minor. -/
set_option autoImplicit false
noncomputable section
open Filter FibonacciSpacing
namespace FibFrame.Gates

def crossGoal : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
  ∃ e : Charges n, legal e ∧ (Numeric.prior:ℝ)+(Numeric.supplement:ℝ)+(Numeric.middleBonus:ℝ)+(Numeric.twoBonus:ℝ)+(Numeric.oddBonus:ℝ)+(Numeric.thirdBonus:ℝ)+(Numeric.sixTailBonus:ℝ)+(Numeric.eightTailBonus:ℝ)+(Numeric.endOneBonus:ℝ)+(Numeric.frontTwoBonus:ℝ)+(Numeric.wideBonus:ℝ)+(Numeric.sharedBonus:ℝ)+(Numeric.lateEightBonus:ℝ)+(Numeric.lateEightFarBonus:ℝ)+(Numeric.deepSixBonus:ℝ)+(Numeric.lastBonus:ℝ) - ε ≤ score n (cross n e)
def countGoal : Prop := ∀ᶠ n : ℕ in atTop, equations n (jetLength n) ≤ n

def archLimit : ℝ :=
  (Numeric.R:ℝ)*Numeric.U + 289/12*((Numeric.pos 3:ℝ)+Numeric.neg 3)
    - (Numeric.D:ℝ)*Numeric.Wp/2 - ((Numeric.j:ℝ)+Numeric.d/2)*Numeric.Wn
    + ((Numeric.j:ℝ)+Numeric.d)^3/(12*(389/2+30)) - Numeric.T - Numeric.T₁ - Numeric.starSaving
    - (Numeric.h:ℝ)^3/1851 + (Numeric.M:ℝ)*
      (targetScale/(Numeric.ν:ℝ) - Numeric.E - Numeric.j + Numeric.L)

def archGoal : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
  ∀ u v : ℤ, goodTest n u v → ∀ p : Selection n (jetLength n), minors n u v p ≠ 0 →
    0 < within n → score n (pairSize (minors n u v p)) ≤ score n (within n) + archLimit + ε

theorem archIdentity :
    archLimit - ((Numeric.prior:ℝ)+(Numeric.supplement:ℝ)+(Numeric.middleBonus:ℝ)+(Numeric.twoBonus:ℝ)+(Numeric.oddBonus:ℝ)+(Numeric.thirdBonus:ℝ)+(Numeric.sixTailBonus:ℝ)+(Numeric.eightTailBonus:ℝ)+(Numeric.endOneBonus:ℝ)+(Numeric.frontTwoBonus:ℝ)+(Numeric.wideBonus:ℝ)+(Numeric.sharedBonus:ℝ)+(Numeric.lateEightBonus:ℝ)+(Numeric.lateEightFarBonus:ℝ)+(Numeric.deepSixBonus:ℝ)+(Numeric.lastBonus:ℝ)) - (Numeric.M:ℝ)*Numeric.massIncl =
      (Numeric.energy Numeric.massIncl:ℝ) := by
  unfold archLimit targetScale Numeric.energy Numeric.cost
  push_cast
  ring

theorem no_exceptional_of_estimates (hc : countGoal) (hx : crossGoal) (ha : archGoal) :
    ¬ Exceptional sumFib (Numeric.ν:ℝ) := by
  intro hex
  let ε : ℝ := 1/10^13
  have he : 0 < ε := by unfold ε;norm_num
  obtain ⟨n,⟨u,v,hv⟩,hr,⟨e,he',hb⟩,h₁,h₂⟩ := ((goodTest_frequently hex).and_eventually
    (hc.and ((hx ε he).and ((ha ε he).and (arithmetic_score hex he))))).exists
  obtain ⟨p,hp,hw,hp'⟩ := h₂ hr u v hv.1.ne' e he'
  have hj := h₁ u v hv p hp hw
  have hs : (Numeric.energy Numeric.massIncl:ℝ) < -11*ε := by
    unfold ε
    convert (show (Numeric.energy Numeric.massIncl:ℝ) < -11/10^13 from
      by exact_mod_cast Numeric.margin) using 1
    ring
  linarith only [hj,hs,archIdentity,hp',hb,he]

theorem bound_of_estimates (hc : countGoal) (hx : crossGoal) (ha : archGoal) :
    Irrational sumFib ∧
    (⨆ w : ℝ, ⨆ (_ : Exceptional sumFib w), (w : EReal)) ≤ ((Numeric.ν : ℝ) : EReal) := by
  refine ⟨ReciprocalDensity.exponent_bound.1,iSup_le fun w => iSup_le fun hw => ?_⟩
  rw [EReal.coe_le_coe_iff]
  by_contra! h
  apply no_exceptional_of_estimates hc hx ha
  exact weaken hw h

end FibFrame.Gates
