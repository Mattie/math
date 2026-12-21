module

public import StarPrice
public import JetPositiveGate

@[expose] public section

open Finset Filter

namespace FibFrame.Gates

def StarColumnBound : Prop :=
  ∃ S B C : ℝ, 0 ≤ S ∧ 0 ≤ B ∧ 0 ≤ C ∧
    ∀ n (i : RootIndex n), isStar i → S ≤ radial i →
      ∀ r : Bool, ‖component r (adjustedGate false i.1.val i.2)‖ ≤
        B*Real.exp (-100*jetPhiLog*(radial i)^2/4+C*radial i)

theorem star_gate_bound (hstar : StarColumnBound) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ n (i : RootIndex n), i ∈ band n true →
      ∀ r : Bool, ‖component r (adjustedGate false i.1.val i.2)‖ ≤
        B*Real.exp (jetPhiLog*(289*(radial i)^2/4-starPrice i)+C*radial i) := by
  classical
  obtain ⟨S,L,F,hS,hL,hF,hs⟩ := hstar
  obtain ⟨B,C,hB,hC,h⟩ := positive_gate_bound
  let D := 389*jetPhiLog*S^2/4
  let B' := max L (B*Real.exp D)
  let C' := max F C
  have hκ := jetPhiLog_pos
  have hD : 0 ≤ D := by positivity
  have hBB : B ≤ B' := (le_mul_of_one_le_right hB (Real.one_le_exp hD)).trans (le_max_right ..)
  refine ⟨B',C',hB.trans hBB,hC.trans (le_max_right ..),fun n i hi r => ?_⟩
  let s := radial i
  have hs0 := (radial_pos i).le
  have hCs := mul_le_mul_of_nonneg_right (le_max_right F C) hs0
  by_cases hb : isStar i
  · rw [starPrice,ite_eq_left hb]
    by_cases hr : S ≤ s
    · refine (hs n i hb hr r).trans (mul_le_mul (le_max_left ..) (Real.exp_le_exp.mpr ?_)
        (Real.exp_pos _).le (hB.trans hBB))
      have hf := mul_le_mul_of_nonneg_right (le_max_left F C) hs0
      nlinarith only [hf]
    · have hsSq := pow_le_pow_left₀ hs0 (le_of_not_ge hr) 2
      refine (h n i hi r).trans ?_
      calc
        _ ≤ B * Real.exp (D+(jetPhiLog*(289*s^2/4-389*s^2/4)+C'*s)) := by
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
          dsimp [D,C']
          nlinarith only [mul_le_mul_of_nonneg_left hsSq hκ.le,hCs]
        _ ≤ _ := by
          rw [Real.exp_add,← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le
  · rw [starPrice,ite_eq_right hb,sub_zero]
    refine (h n i hi r).trans (mul_le_mul hBB (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (hB.trans hBB))
    nlinarith only [hCs]

noncomputable def starGateCost {n : ℕ} (i : RootIndex n) (a : ℕ) : ℝ :=
  gateCost i a-starPrice i

def StarPositiveData {n : ℕ} (ε : ℝ) (i : RootIndex n) (c : ℕ → ℂ) (P : Piece) : Prop :=
  (∀ (r : Bool) (l : ℕ), l ≤ topDeg n →
    positiveAt i r l = freeRow (jetLength n) c r l + P.full (jetLength n) true r l) ∧
  (∀ (r : Bool) (l : ℕ), l ≤ topDeg n → ∀ a ≤ jetLength n,
    ‖P.term (jetLength n) true a r l‖ ≤
      Real.exp (jetPhiLog * (ε*(n:ℝ)^2 + starGateCost i a)))

def StarPositiveGoal : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
  ∀ i ∈ band n true, ∃ c P, StarPositiveData ε i c P
theorem star_positive_goal_of_bound (hstar : StarColumnBound) : StarPositiveGoal := by
  intro ε hε
  obtain ⟨B,C,hB,hC,hgate⟩ := star_gate_bound hstar
  obtain ⟨R,hR,hcoef⟩ := positiveSeries_geometric
  have hκ := jetPhiLog_pos
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  let S := Real.log R/jetPhiLog
  have hS : 0 ≤ S := div_nonneg (Real.log_nonneg hR) hκ.le
  let K := B+C+2+jetPhiLog*S
  have hK : 0 ≤ K := by positivity
  filter_upwards [eventually_ge_atTop (1:ℕ), eventually_linear_absorb (A := K) (mul_pos hκ hε)] with n hn hlarge i hi
  let u := adjustedGate false i.1.val i.2
  let y := (coordPoint i)⁻¹
  let s := radial i
  let J := jetLength n
  let A := B*Real.exp (jetPhiLog*(289*s^2/4-starPrice i)+C*s)
  have hx : ‖y‖ = Real.exp (-jetPhiLog*s) := positive_coord_inv_norm i hi
  have hs0 : 0 ≤ s := (radial_pos i).le
  have hsn : s ≤ (n:ℝ) := radial_le_n i
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hJn : (J:ℝ) ≤ n := by exact_mod_cast jetLength_le n
  have hU (r : Bool) : ‖component r u‖ ≤ A := hgate n i hi r
  have hy1 : ‖y‖ ≤ 1 := by
    rw [hx]
    exact Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hκ.le hs0])
  have hBexp : B ≤ Real.exp (B*(n:ℝ)) := by
    refine (by linarith only [Real.add_one_le_exp B] : B ≤ Real.exp B).trans (Real.exp_le_exp.mpr ?_)
    linarith only [mul_le_mul_of_nonneg_left hn1 hB]
  by_cases hsmall : S ≤ s
  · have hy : R*‖y‖ ≤ 1 := by
      rw [hx,← Real.exp_log hR0,← Real.exp_add]
      apply Real.exp_le_one_iff.mpr
      have h := (div_le_iff₀ hκ).mp hsmall
      linarith
    refine ⟨(fun t => u.1*y^t),qPiece J y u,?_,?_⟩
    · intro r l _
      exact qPiece_split J y u r l
    · intro r l _ a ha
      have hu₁ : ‖u.1‖ ≤ A := hU false
      have hu₂ : ‖u.2‖ ≤ A := hU true
      refine (qPiece_norm hR hcoef hy hu₁ hu₂ r l a ha).trans ?_
      have hpoly : (J:ℝ)+2 ≤ Real.exp (2*(n:ℝ)) := by
        linarith only [hJn,hn1,Real.add_one_le_exp (2*(n:ℝ))]
      rw [hx,← Real.exp_natCast_mul]
      dsimp [A]
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul hpoly (mul_le_mul_of_nonneg_right hBexp (Real.exp_pos _).le) (by positivity) (by positivity))
        (Real.exp_pos _).le).trans ?_
      simp only [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hcs := mul_le_mul_of_nonneg_left hsn hC
      have hxs : 0 ≤ jetPhiLog*S*(n:ℝ) := by positivity
      dsimp [starGateCost,gateCost,K] at hlarge ⊢
      nlinarith only [hcs,hxs,hlarge]
  · let P : Piece := ⟨fun _ => 0, fun r l => y^l*component r u⟩
    refine ⟨(fun _ => 0),P,?_,?_⟩
    · intro r l _
      rw [Piece.full_split]
      simp only [freeRow,zero_mul,sum_const_zero,zero_add,P]
      rfl
    · intro r l _ a ha
      change ‖P.term J true a r l‖ ≤ _
      by_cases haJ : a = J
      · subst a
        simp only [Piece.term,ite_true,P]
        rw [norm_mul,norm_pow]
        refine (mul_le_mul (pow_le_one₀ (norm_nonneg _) hy1) (hU r) (norm_nonneg _) (by positivity)).trans ?_
        rw [one_mul]
        dsimp [A]
        refine (mul_le_mul_of_nonneg_right hBexp (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hJ := mul_le_mul hJn (le_of_not_ge hsmall) hs0 (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
        have hcs := mul_le_mul_of_nonneg_left hsn hC
        dsimp [starGateCost,gateCost,K] at hlarge ⊢
        nlinarith only [hcs,mul_le_mul_of_nonneg_left hJ hκ.le,hlarge,
          (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
      · simp only [Piece.term,ite_eq_right haJ,P,zero_mul,norm_zero]
        positivity

end FibFrame.Gates
