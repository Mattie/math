module

public import DualMoment

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Finset Filter Topology FibonacciPrimary FibonacciSort
open FibonacciSpacing.Numeric

def DualSampleBound : Prop := ∀ {ε : ℝ}, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ Q : Fin (gridCount n) → Bool, ∀ Dp : Fin (gridCount n) → ℕ,
      (∀ i, Dp i ≤ gridCount n) →
      (∀ i k, Q i = Q k → Dp i < gridCount n → Dp i = Dp k → i = k) →
      (∑ i, rawSampleScore n i (Q i) (Dp i))/(n:ℝ)^3 -
        (typeCount Q:ℝ)/(n:ℝ)*dualWeight ≤
          (M:ℝ)*(-(E:ℝ)-(j:ℝ)+(L:ℝ))-(T:ℝ)-(T₁:ℝ)+ε

theorem dual_aggregate (hSort : DualSampleBound) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (t : RootIndex n → ℕ) (Q : Fin (gridCount n) → Bool)
      (a : Fin (gridCount n) → ℕ),
      (∀ i ∈ band n true, t i ≤ jetLength n) →
      (∀ i ∈ band n true, ∀ k ∈ band n true, starTag i = starTag k → t i < jetLength n → t i=t k → i=k) →
      (∀ i, a i ≤ jetLength n) →
      (∀ i k, Q i=Q k → a i < jetLength n → a i=a k → i=k) →
      (∀ i ∈ band n true, ∀ k, Q k=starTag i → t i < jetLength n → t i ≠ a k) →
      ((∑ k, rawSampleScore n k (Q k) (a k))-(∑ i ∈ band n true,(t i:ℝ)*radial i)+
        (dualMin (n:=n) starTag true+dualMin (n:=n) starTag false)/2 +
        (gridCount n:ℝ)*dualMoment (n:=n) starTag false)/(n:ℝ)^3 ≤
      (M:ℝ)*(-(E:ℝ)-(j:ℝ)+(L:ℝ))-(T:ℝ)-(T₁:ℝ)+ε := by
  have hW := dualMoment_limit
  have hW' := hW.eventually (lt_mem_nhds (by linarith : dualWeight-ε/4 < dualWeight))
  have hDiag := radial_diag_vanish.eventually (gt_mem_nhds (by linarith : (0:ℝ) < ε/4))
  filter_upwards [eventually_positive_capacity,eventually_gt_atTop (0:ℕ),
    hSort (by linarith : 0 < ε/2),hW',hDiag] with
    n hncap hn0 hnSort hnW hnDiag t Q a ht htD ha haD hCross
  obtain ⟨A',hAc,hAd,hRaw⟩ := dual_compress starTag hncap ht htD ha haD hCross
  have hS := hnSort Q A' hAc hAd
  have hn : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hNorm :
      ((∑ k, rawSampleScore n k (Q k) (a k))-(∑ i ∈ band n true,(t i:ℝ)*radial i)+
        (dualMin (n:=n) starTag true+dualMin (n:=n) starTag false)/2 +
        (gridCount n:ℝ)*dualMoment (n:=n) starTag false)/(n:ℝ)^3 ≤
      (∑ k, rawSampleScore n k (Q k) (A' k))/(n:ℝ)^3 -
        ((typeCount Q:ℝ)/(n:ℝ))*((dualMoment (n:=n) starTag true - dualMoment (n:=n) starTag false)/(n:ℝ)^2) +
        (∑ i ∈ band n true,radial i)/2/(n:ℝ)^3 := by
    have hh := div_le_div_of_nonneg_right hRaw (by positivity : (0:ℝ) ≤ (n:ℝ)^3)
    convert hh using 1
    ring
  have hq0 : 0 ≤ (typeCount Q:ℝ)/(n:ℝ) := by positivity
  have hq1 : (typeCount Q:ℝ)/(n:ℝ) ≤ 1 := by
    apply (div_le_iff₀ hn).mpr
    rw [one_mul]
    have hC : typeCount Q ≤ gridCount n := by
      simpa [typeCount] using card_filter_le (univ : Finset (Fin (gridCount n))) (fun i => Q i=true)
    exact_mod_cast (hC.trans ((Nat.le_add_left _ _).trans (hncap.trans (jetLength_le n))))
  have hWerr : ((typeCount Q:ℝ)/(n:ℝ))*(dualWeight-(dualMoment (n:=n) starTag true - dualMoment (n:=n) starTag false)/(n:ℝ)^2) ≤ ε/4 :=
    (mul_le_mul_of_nonneg_left (by linarith : dualWeight-(dualMoment (n:=n) starTag true - dualMoment (n:=n) starTag false)/(n:ℝ)^2 ≤ ε/4)
      hq0).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hq1 (by linarith : 0 ≤ ε/4))
  linarith only [hNorm,hS,hWerr,hnDiag]



end FibFrame.Gates
