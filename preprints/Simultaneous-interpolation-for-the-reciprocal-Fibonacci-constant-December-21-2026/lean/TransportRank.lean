module

public import OrbitTransfer
public import Errors
public import ThinGoldenInvariant

@[expose] public section

set_option autoImplicit false
open MeasureScout Thin Polynomial
open scoped goldenRatio
noncomputable section
namespace FibFrame

/-- Starting two steps in places every row in the uniform error regime. -/
def time (n : ℕ) := 2*(2+n)
theorem time_even (n : ℕ) : 2 ∣ time n := dvd_mul_right _ _
theorem time_next (n : ℕ) : time (n+1) = time n + 2 := by unfold time; omega
theorem time_point (n : ℕ) : point goldenAlpha (time n) = goldenX (2+n) := by
  rw [point,time, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rfl

def rawQ (n : ℕ) := column GoldenField (time n) 1 0
def rawP (n : ℕ) := column GoldenField (time n) 0 (-1)

theorem column_wr {K : Type*} [Field K] [CharZero K] (m : ℕ) :
    rowDet (column K m 1 0) (column K m 0 (-1)) ≠ 0 := by
  have hw : (wr (6*m) (m/2) m:K) ≠ 0 := by exact_mod_cast wr_ne (6*m) (m/2) m
  rw [wr,Rat.cast_sub,Rat.cast_mul,Rat.cast_mul] at hw
  exact hw

theorem raw_bound (n i : ℕ) :
    |err (6*time n) (time n/2) (time n+i)| ≤
      Real.exp (-(392*Real.log φ/2)*(n:ℝ)^2 + 0*n + 0) := by
  refine (error_upper _ _ (time_even n) (by unfold time; omega)).trans ?_
  unfold phiExp time
  push_cast
  apply Real.exp_le_exp.mpr
  have hp := Real.log_pos Real.one_lt_goldenRatio
  linarith only [hp, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hp.le]

theorem raw_errors (n : ℕ) (σ : GoldenField →+* ℝ) :
    |σ (rawQ n).1 * xi - σ (rawP n).1| ≤
        Real.exp (-(392*Real.log φ/2)*(n:ℝ)^2 + 0*n + 0) ∧
    |σ (rawQ n).2 * xi - σ (rawP n).2| ≤
        Real.exp (-(392*Real.log φ/2)*(n:ℝ)^2 + 0*n + 0) := by
  simp only [rawQ,rawP,column,Prod.map_fst,Prod.map_snd,Rat.coe_castHom,map_ratCast]
  exact ⟨raw_bound n 0, raw_bound n 1⟩

def orbitWeight (d : ℕ) (b : ℚ) (n : ℕ) : GoldenField :=
  goldenX (2+n)^d * ↑(b * ratio (time n))

theorem orbitWeight_ne (d : ℕ) {b : ℚ} (hb : b ≠ 0) (n : ℕ) : orbitWeight d b n ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ ?_) ?_
  · rw [← time_point]
    exact point_ne goldenAlpha_sq _
  · exact_mod_cast mul_ne_zero hb (ratio_ne (time n))

theorem orbitWeight_log (d : ℕ) {b : ℚ} (hb : b ≠ 0) (n : ℕ) :
    Real.log (|goldenEmbPlus (orbitWeight d b n)| * |goldenEmbMinus (orbitWeight d b n)|) ≤
      464*Real.log φ*n + (1380*Real.log φ+2*Real.log |(b:ℝ)|) := by
  have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  have hc : (ratio (time n):ℝ) ≠ 0 := by exact_mod_cast ratio_ne (time n)
  rw [orbitWeight,goldenX_pair_norm_adjustment,map_ratCast,map_ratCast,Rat.cast_mul,
    ← sq,Real.log_pow, abs_mul,Real.log_mul (abs_ne_zero.mpr hb') (abs_ne_zero.mpr hc)]
  have h := ratio_log (time n)
  unfold time at h ⊢
  push_cast at h ⊢
  linarith only [h]

def represents (M : Block GoldenField[X]) (d : ℕ) (b : ℚ) : Prop :=
  ∀ z : GoldenField, z ≠ 0 → M.map (evalRingHom z) =
    (chart goldenAlpha z).transfer.scale (z^d * b)

theorem raw_transport {M : Block GoldenField[X]} {d : ℕ} {b : ℚ}
    (hM : represents M d b) (n : ℕ) (u v : ℚ) :
    transferColumn M.a M.b M.c M.d (goldenX (2+n)) (column GoldenField (time n) u v) =
      rowScale (orbitWeight d b n) (column GoldenField (time (n+1)) u v) := by
  change (M.map (evalRingHom (goldenX (2+n)))).act _ = orbitWeight d b n • _
  rw [orbitWeight,time_next,← time_point,hM _ (point_ne goldenAlpha_sq _),
    Block.act_scale, chart_stride goldenAlpha_sq _ (time_even n),← mul_smul,
    mul_assoc, Rat.cast_mul]

/-- Every polynomial normalization of the orbit transfer by a nonzero
rational and a power of X excludes a nonzero invariant polynomial row. -/
theorem rank_of_transport {M : Block GoldenField[X]} {d : ℕ} {b : ℚ}
    (hb : b ≠ 0) (hM : represents M d b)
    (hξ₀ : xi ∉ Set.range goldenEmbPlus) (hξ₁ : xi ∉ Set.range goldenEmbMinus)
    {A : GoldenField[X] × GoldenField[X]} (hA : A ≠ 0) :
    rowDet A (transferRow (tau goldenAlpha) M.a M.b M.c M.d A) ≠ 0 := by
  exact golden_shifted_det_ne_zero 2 M.a M.b M.c M.d xi hξ₀ hξ₁
    (orbitWeight d b) rawQ rawP (orbitWeight_ne d hb) (fun n => column_wr (time n))
    (fun n => raw_transport hM n 1 0) (fun n => raw_transport hM n 0 (-1))
    (464*Real.log φ) (1380*Real.log φ+2*Real.log |(b:ℝ)|) (392*Real.log φ) 0 0
    (by linarith [Real.log_pos Real.one_lt_goldenRatio]) (orbitWeight_log d hb)
    (fun n σ _ => raw_errors n σ) hA

end FibFrame
