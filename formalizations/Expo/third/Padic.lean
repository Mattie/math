module

public import Lower
public import FiniteAnalytic
public import Expansion
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # Sharp counts over the completed algebraic closure of the p-adics -/

noncomputable section

namespace Expo.PadicDisk

variable (p : ℕ) [Fact p.Prime]

/-- The convergence radius p^(-1/(p-1)). -/
def radius : ℝ := (p : ℝ)⁻¹ ^ (((p - 1 : ℕ) : ℝ)⁻¹)

def inclusion : ℤ_[p] →+* ℂ_[p] :=
  (algebraMap ℚ_[p] ℂ_[p]).comp (PadicInt.Coe.ringHom (p := p))

def split (x : ℂ_[p]) : Prop := ∃ y : ℤ_[p], inclusion p y = x

theorem norm_inclusion (x : ℤ_[p]) : ‖inclusion p x‖ = ‖x‖ :=
  PadicComplex.norm_extends' p (x : ℚ_[p])

theorem radius_spec : 0 < radius p ∧ radius p < 1 ∧
    radius p ^ (p - 1) = ‖(p : ℂ_[p])‖ := by
  have hp : p.Prime := Fact.out
  have h1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have h0 : 0 < (p : ℝ) := zero_lt_one.trans h1
  have hsub : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  unfold radius
  refine ⟨Real.rpow_pos_of_pos (inv_pos.mpr h0) _,
    Real.rpow_lt_one (by positivity) (inv_lt_one_of_one_lt₀ h1) (by positivity), ?_⟩
  rw [Real.rpow_inv_natCast_pow (by positivity) hsub.ne',
    ← map_natCast (inclusion p), norm_inclusion, PadicInt.norm_def,
    PadicInt.coe_natCast, Padic.norm_p]

theorem split_residue (x : ℂ_[p]) (hx : split p x) : Residues.RationalResidue p x := by
  obtain ⟨y,rfl⟩ := hx
  refine ⟨y.zmodRepr, y.zmodRepr_lt_p, ?_⟩
  rw [← map_natCast (inclusion p), ← map_sub, ← map_natCast (inclusion p),
    norm_inclusion,norm_inclusion]
  obtain ⟨w,hw⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp (y.norm_sub_zmodRepr_lt_one)
  rw [hw,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one w)

theorem exact_split {n b : ℕ} (hn : n ≤ p) (hb : 1 ≤ b)
    (hlo : Triangle.T (b + 1) ≤ n) (hhi : n < Triangle.T (b + 2)) :
    IsGreatest (counts ℂ_[p] (radius p) n (split p)) (b * p + Triangle.bonus n b) := by
  obtain ⟨hr,hr1,hrad⟩ := radius_spec p
  exact Expo.exact_split Fact.out hn hb hr hr1 hrad hlo hhi (split_residue p)
    (fun i => ⟨i,map_natCast (inclusion p) i⟩)

theorem exact_unrestricted {n : ℕ} (hn : 2 ≤ n) :
    IsGreatest (counts ℂ_[p] (radius p) n (fun _ => True)) (p ^ (n - 2)) := by
  obtain ⟨hr,hr1,hrad⟩ := radius_spec p
  exact Expo.exact_unrestricted Fact.out hn hr hr1 hrad

end Expo.PadicDisk

end
