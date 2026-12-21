module

public import JetPositivePiece

@[expose] public section

open Finset Filter FibonacciMass

namespace FibFrame.Gates

open Thin Packed

theorem positive_coord_inv_norm {n : ℕ} (i : RootIndex n) (hi : i ∈ band n true) :
    ‖(coordPoint i)⁻¹‖ = Real.exp (-jetPhiLog*radial i) := by
  have hm := (mem_filter.mp hi).2
  rw [norm_inv,coordPoint,point_norm (rootAllowed i),signedRadius,hm,← Real.exp_neg,neg_mul]
  simp only [ite_true,radial]

theorem positive_gate_bound :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ n (i : RootIndex n), i ∈ band n true →
      ∀ r : Bool, ‖component r (adjustedGate false i.1.val i.2)‖ ≤
        B*Real.exp (jetPhiLog*289*(radial i)^2/4+C*radial i) := by
  obtain ⟨S,B,C,hS,hB,hC,hlarge⟩ := forward_circle_rows
  let K := ⌈8*S⌉₊+1
  let Small := Σ m : Mode, Σ r : Fin K, Fiber (m,r.val)
  let U₀ (v : Small) := adjustedGate false (v.1,v.2.1.val) v.2.2
  let B₀ := ∑ v : Small, (‖(U₀ v).1‖+‖(U₀ v).2‖)
  have hB₀ : 0 ≤ B₀ := sum_nonneg fun _ _ => by positivity
  have hκ := jetPhiLog_pos
  let B' := max (17*B) B₀
  have hBB : 17*B ≤ B' := le_max_left ..
  have hB₀B : B₀ ≤ B' := le_max_right ..
  have hB' : 0 ≤ B' := hB₀.trans hB₀B
  refine ⟨B',C,hB',hC,fun n i hi r => ?_⟩
  let s := radial i
  let y := (coordPoint i)⁻¹
  have hs0 : 0 ≤ s := (radial_pos i).le
  have hm := (mem_filter.mp hi).2
  by_cases hs : S ≤ s
  · have hh := gate_height_log_radii i.1.val.1 i.1.val.2
    have hl := hlarge s hs y (positive_coord_inv_norm i hi) (height i.1.val.1 i.1.val.2) hh.1 hh.2
    have hQ := normalized_gate_column_entries
      ((U true (height i.1.val.1 i.1.val.2)).map (Polynomial.eval₂RingHom plusOrderComplex y⁻¹))
      (gateScale plusOrderComplex true y⁻¹ (height i.1.val.1 i.1.val.2)) (pick i.1.val.1 i.1.val.2)
      (pick_le ..) hl.2
    have he : adjustedGate false i.1.val i.2 =
        jetGateColumn plusOrderComplex true y⁻¹ (height i.1.val.1 i.1.val.2) (pick i.1.val.1 i.1.val.2) := by
      change jetGateColumn plusOrderComplex i.1.val.1.positive (coordPoint i)
        (height i.1.val.1 i.1.val.2) (pick i.1.val.1 i.1.val.2) = _
      rw [hm,show y⁻¹ = coordPoint i by dsimp only [y]; rw [inv_inv]]
    have h : ‖component r (adjustedGate false i.1.val i.2)‖ ≤
        (17*B)*Real.exp (289*jetPhiLog*s^2/4+C*s) := by
      rw [he]
      cases r
      · simpa only [jetGateColumn,component,Bool.false_eq_true,ite_false,mul_assoc] using hQ.1
      · simpa only [jetGateColumn,component,ite_true,mul_assoc] using hQ.2
    rw [mul_comm jetPhiLog 289]
    exact h.trans (mul_le_mul_of_nonneg_right hBB (Real.exp_pos _).le)
  · have hm8 : (i.1.val.1.slope:ℝ) ≤ 8 := by exact_mod_cast (slope_range i.1.val.1).2
    have hm0 : 0 < (i.1.val.1.slope:ℝ) := by exact_mod_cast (slope_range i.1.val.1).1
    have hr : (i.1.val.2:ℝ) ≤ 8*S := by
      have h := mul_le_mul (le_of_not_ge hs) hm8 hm0.le (by linarith : 0 ≤ S)
      change ((i.1.val.2:ℝ)/(i.1.val.1.slope:ℝ))*i.1.val.1.slope ≤ _ at h
      rw [div_mul_cancel₀ _ hm0.ne', mul_comm S] at h
      exact h
    let v : Small := ⟨i.1.val.1, ⟨i.1.val.2, Nat.lt_succ_of_le
      (by exact_mod_cast hr.trans (Nat.le_ceil (8*S)))⟩, i.2⟩
    have hh : ‖(U₀ v).1‖+‖(U₀ v).2‖ ≤ B₀ :=
      single_le_sum (f := fun w : Small => ‖(U₀ w).1‖+‖(U₀ w).2‖) (fun w _ => by positivity) (mem_univ v)
    have hc : ‖component r (adjustedGate false i.1.val i.2)‖ ≤ B₀ := by
      change ‖component r (U₀ v)‖ ≤ _
      cases r <;> simp only [component,Bool.false_eq_true,ite_false,ite_true]
      · linarith only [hh,norm_nonneg (U₀ v).2]
      · linarith only [hh,norm_nonneg (U₀ v).1]
    exact hc.trans (hB₀B.trans (le_mul_of_one_le_right hB'
      (Real.one_le_exp (by change 0 ≤ jetPhiLog*289*s^2/4+C*s; positivity))))

theorem eventually_linear_absorb {A δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, A*(n:ℝ) ≤ δ*(n:ℝ)^2 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (A/δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  have h : A ≤ δ*n := by
    have h' := (div_lt_iff₀ hδ).mp (hN.trans_le (Nat.cast_le.mpr hn))
    linarith
  nlinarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]

theorem positiveGoal_proof : positiveGoal := by
  intro ε hε
  obtain ⟨B,C,hB,hC,hgate⟩ := positive_gate_bound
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
  let A := B*Real.exp (jetPhiLog*289*s^2/4+C*s)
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
      simp only [mul_assoc,← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hcs := mul_le_mul_of_nonneg_left hsn hC
      have hxs : 0 ≤ jetPhiLog*S*(n:ℝ) := by positivity
      dsimp [gateCost,K] at hlarge ⊢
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
        dsimp [gateCost,K] at hlarge ⊢
        nlinarith only [hcs,mul_le_mul_of_nonneg_left hJ hκ.le,hlarge,
          (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
      · simp only [Piece.term,ite_eq_right haJ,P,zero_mul,norm_zero]
        positivity

end FibFrame.Gates
