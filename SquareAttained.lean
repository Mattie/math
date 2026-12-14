module

public import SquareNorm
public import SquareVal

@[expose] public section

namespace Multiplicity

variable {p b u q D H e j d : ℕ} [hp : Fact p.Prime] {α : ℝ}

theorem square_attained (hb : b = p^j) (hH : H = p^e) (hj : 1 < j) (he : j < e)
    (hu : ¬ p ∣ u) (hub : u < b) (hd : padicValNat p D = 1) (hq : q + D = H+b)
    (hqu : 3 ≤ q+u) (h₀ : α*u - d ≤ α*b - j)
    (h₁ : α*b - j - 1 < α*u - d) (h₂ : α*D < e + (j:ℝ) - 2) :
    q+u-3 ∈ attainable p 3 α (H+b) := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0:ℝ) < p := by linarith
  let a : PadicComplex p := ↑(p^d:ℕ)
  have ha : ‖a‖ = (p:ℝ)^(-(d:ℝ)) := norm_nat_pow p d
  have hA : ‖a‖ ≤ 1 := by
    rw [ha]; exact Real.rpow_le_one_of_one_le_of_nonpos hp1.le (by simp)
  obtain ⟨hu1,hq1,hqb,hqu1,hmb,hmu⟩ := square_val hb hH hj he hu hd hq
  have hb1 : ‖(b:PadicComplex p)‖ = (p:ℝ)^(-(j:ℝ)) := hb ▸ norm_nat_pow p j
  have hH1 : ‖(H:PadicComplex p)‖ = (p:ℝ)^(-(e:ℝ)) := hH ▸ norm_nat_pow p e
  have hr := rad_pos p α
  have hD : D ≠ 0 := by intro h; simp [h] at hd
  have hi' := hi_last (a := a) hub (show q < H+b by omega) hmb
    (by rw [norm_div,norm_mul,hu1,hmu,mul_one,div_one]; exact hA)
  let F := ![(1:PowerSeries (PadicComplex p)),lo b u a,hi H b u q a]
  have hw : Last (wr F) ((p:ℝ)^α) (q+u-3) := by
    apply square_last hr (show 0 < H by rw [hH]; exact pow_pos hp.out.pos e) hqu
    · rw [norm_mul,hu1,mul_one,ha,hb1,← Real.rpow_mul_natCast hp0.le,
        ← Real.rpow_mul_natCast hp0.le,← Real.rpow_add hp0,← Real.rpow_add hp0,
        Real.rpow_le_rpow_left_iff hp1]
      linarith
    · simp only [norm_mul,hq1,hqb,hqu1,ha,hu1,hb1,mul_one,← Real.rpow_mul_natCast hp0.le,
        ← Real.rpow_add hp0,Real.rpow_lt_rpow_left_iff hp1,Nat.cast_add]
      linarith
    · have heq : (q:ℝ)+D = H+b := by exact_mod_cast hq
      simp only [norm_mul,hq1,hqu1,ha,hu1,hb1,hH1,mul_one,← Real.rpow_mul_natCast hp0.le,
        ← Real.rpow_add hp0,Real.rpow_lt_rpow_left_iff hp1,Nat.cast_add]
      linarith [congrArg (fun x : ℝ => α*x) heq]
  have hn : wr F ≠ 0 := by
    intro h
    have := hw.pos
    simp [h, weight] at this
  refine ⟨F, wr_independent hn, ?_, hw, hi H b u q a, Submodule.subset_span ⟨2,rfl⟩,
    H+b,le_rfl,hi'⟩
  intro i
  fin_cases i
  · simpa [F] using conv_pow (PadicComplex p) hr 0
  · exact (conv_term hr _ _).add (conv_term hr _ _) hr
  · exact ((conv_term hr _ _).add (conv_term hr _ _) hr).add (conv_term hr _ _) hr

#print axioms square_attained
end Multiplicity
