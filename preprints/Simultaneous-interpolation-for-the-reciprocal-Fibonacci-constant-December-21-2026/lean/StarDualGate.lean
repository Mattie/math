module

public import StarPriceMoment
public import StarPriceVerified

@[expose] public section

open Filter Finset
open scoped PowerSeries

namespace FibFrame.Gates

noncomputable def gateKind {n : ℕ} (i : RootIndex n) : Bool :=
  open Classical in if isStar i then false else true

theorem gateKind_of_star {n : ℕ} {i : RootIndex n} (hi : isStar i) : gateKind i = false := by
  classical
  simp [gateKind, hi]

theorem gateKind_of_not_star {n : ℕ} {i : RootIndex n} (hi : ¬ isStar i) : gateKind i = true := by
  classical
  simp [gateKind, hi]

noncomputable def starDualCost {n : ℕ} (i : RootIndex n) (a : ℕ) : ℝ :=
  gateCost i a - starPrice i - (jetLength n : ℝ)*starMoment 1 i

def StarDualData {n : ℕ} (ε : ℝ) (i : RootIndex n) (c : ℕ → ℂ) (P : Piece) : Prop :=
  (∀ (r : Bool) (l : ℕ), l ≤ topDeg n →
    positiveAt i r l = freeRow (jetLength n) c r l + P.full (jetLength n) (gateKind i) r l) ∧
  (∀ (r : Bool) (l : ℕ), l ≤ topDeg n → ∀ a ≤ jetLength n,
    ‖P.term (jetLength n) (gateKind i) a r l‖ ≤
      Real.exp (jetPhiLog*(ε*(n:ℝ)^2 + starDualCost i a)))

def StarDualGoal : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
  ∀ i ∈ band n true, ∃ c P, StarDualData ε i c P

theorem starDual_of_alignment (hstar : StarColumnBound) (halign : StarAlignment) : StarDualGoal := by
  classical
  intro ε hε
  obtain ⟨S₀,hS₀,hA⟩ := halign
  obtain ⟨B,C,hB,hC,hgate⟩ := star_gate_bound hstar
  obtain ⟨R,hR,hcoef⟩ := positiveSeries_geometric
  have hκ := jetPhiLog_pos
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hlog : 0 ≤ Real.log R := Real.log_nonneg hR
  let S := max S₀ (Real.log (2*R)/jetPhiLog)
  have hS : 0 ≤ S := hS₀.trans (le_max_left ..)
  let K := B+C+1+2*Real.log R+2*jetPhiLog*S
  filter_upwards [star_positive_goal_of_bound hstar ε hε,eventually_ge_atTop (1:ℕ),
    eventually_linear_absorb (A := K) (mul_pos hκ hε)] with n hplain hn hlarge i hi
  by_cases hbi : isStar i
  · let u := adjustedGate false i.1.val i.2
    let y := (coordPoint i)⁻¹
    let s := radial i
    let J := jetLength n
    let F := jetPhiLog*(289*s^2/4-starPrice i)+C*s
    have hx : ‖y‖ = Real.exp (-jetPhiLog*s) := positive_coord_inv_norm i hi
    have hs0 : 0 ≤ s := (radial_pos i).le
    have hsn : s ≤ (n:ℝ) := radial_le_n i
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hJn : (J:ℝ) ≤ n := by exact_mod_cast jetLength_le n
    have hU (r : Bool) : ‖component r u‖ ≤ B*Real.exp F := hgate n i hi r
    have hy1 : ‖y‖ ≤ 1 := by
      rw [hx]
      exact Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hκ.le hs0])
    have hBexp : B ≤ Real.exp (B*(n:ℝ)) := by
      refine (by linarith only [Real.add_one_le_exp B] : B ≤ Real.exp B).trans (Real.exp_le_exp.mpr ?_)
      linarith only [mul_le_mul_of_nonneg_left hn1 hB]
    have hprice (a : ℕ) : starDualCost i a = 289*s^2/4-(a:ℝ)*s-starPrice i-(J:ℝ)*s := by
      simp only [starDualCost,gateCost,starMoment,ite_eq_left hbi,pow_one,s,J]
    have hkind : gateKind i = false := gateKind_of_star hbi
    by_cases hS' : S ≤ s
    · have hy : R*‖y‖ ≤ 1/2 := by
        apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
        rw [hx,show R*Real.exp (-jetPhiLog*s)*2 = (2*R)*Real.exp (-jetPhiLog*s) by ring,
          ← Real.exp_log (by positivity : 0 < 2*R),← Real.exp_add]
        apply Real.exp_le_one_iff.mpr
        have hh := (div_le_iff₀ hκ).mp ((le_max_right S₀ _).trans hS')
        linarith only [hh]
      have hu : u.2 = positiveJetValue y*u.1 := hA n i hbi ((le_max_left ..).trans hS')
      refine ⟨(fun t => u.1*y^t),ePiece J y u.1,?_,?_⟩
      · intro r l _
        rw [hkind,← ePiece_split]
        change y^l*component r u = _
        cases r
        · simp only [component,Bool.false_eq_true,ite_false,mul_one]; ring
        · simp only [component,ite_true,hu]; ring
      · intro r l _ a ha
        rw [hkind]
        refine (ePiece_norm hR hcoef hy r l a ha).trans ?_
        have hh := (hU false).trans (mul_le_mul_of_nonneg_right hBexp (Real.exp_pos _).le)
        have htwo : (2:ℝ) ≤ Real.exp n := by linarith only [Real.add_one_le_exp (n:ℝ),hn1]
        have hpow : R^(2*J) ≤ Real.exp (2*Real.log R*n) := by
          calc
            _ = (Real.exp (Real.log R))^(2*J) := by rw [Real.exp_log hR0]
            _ ≤ _ := by
              rw [← Real.exp_natCast_mul,Real.exp_le_exp]
              push_cast
              nlinarith only [mul_le_mul_of_nonneg_left hJn hlog]
        rw [hx,← Real.exp_natCast_mul]
        refine (mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul htwo hh (norm_nonneg _) (Real.exp_pos _).le)
            hpow (by positivity) (by positivity)) (Real.exp_pos _).le).trans ?_
        simp only [mul_assoc,← Real.exp_add]
        rw [hprice]
        apply Real.exp_le_exp.mpr
        have hc := mul_le_mul_of_nonneg_left hsn hC
        have hk := mul_nonneg (mul_nonneg hκ.le hS) (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
        dsimp [K,F] at hlarge ⊢
        push_cast
        nlinarith only [hlarge,hc,hk]
    · let P : Piece := ⟨fun _ => 0, fun r l => y^l*component r u⟩
      refine ⟨(fun _ => 0),P,?_,?_⟩
      · intro r l _
        rw [Piece.full_split]
        simp only [freeRow,zero_mul,sum_const_zero,zero_add,P]
        rfl
      · intro r l _ a ha
        change ‖P.term J (gateKind i) a r l‖ ≤ _
        by_cases haJ : a = J
        · subst a
          simp only [Piece.term,ite_true,P]
          rw [norm_mul,norm_pow]
          refine (mul_le_mul (pow_le_one₀ (norm_nonneg _) hy1) (hU r) (norm_nonneg _) (by positivity)).trans ?_
          rw [one_mul]
          refine (mul_le_mul_of_nonneg_right hBexp (Real.exp_pos _).le).trans ?_
          rw [← Real.exp_add,hprice]
          apply Real.exp_le_exp.mpr
          have hJ := mul_le_mul hJn (le_of_not_ge hS') hs0 (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
          have hcs := mul_le_mul_of_nonneg_left hsn hC
          have hnlog := mul_nonneg hlog (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
          dsimp [K,F] at hlarge ⊢
          nlinarith only [hcs,mul_le_mul_of_nonneg_left hJ hκ.le,hlarge,hnlog,
            (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
        · simp only [Piece.term,ite_eq_right haJ,P,zero_mul,norm_zero]
          positivity
  · obtain ⟨c,P,h⟩ := hplain i hi
    refine ⟨c,P,?_,?_⟩
    · simpa only [gateKind_of_not_star hbi] using h.1
    · simpa only [gateKind_of_not_star hbi,starDualCost,starMoment,ite_eq_right hbi,mul_zero,sub_zero,
        starGateCost] using h.2

theorem verified_star_dual : StarDualGoal :=
  starDual_of_alignment star_bounds.1 star_bounds.2


end FibFrame.Gates
