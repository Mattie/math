module

public import JetGateLaurent
public import GateRank

@[expose] public section

open Polynomial
open scoped BigOperators

namespace FibFrame.Gates

open Packed Thin FibonacciMass

variable {K : Type*} [NormedField K]

def gateDot (u v : K × K) : K := u.1*v.1+u.2*v.2

theorem gateDot_column (M : Block K) (u : K × K) (j : ℕ) :
    gateDot u (chooseColumn M j) = (gateRow M u).1+(j:K)*(gateRow M u).2 := by
  simp only [gateDot, chooseColumn, gateRow, jetMatrixAction, LinearMap.coe_mk, AddHom.coe_mk]
  ring

theorem gateDot_smul (k : K) (u v : K × K) :
    gateDot u (k • v) = k * gateDot u v := by
  simp only [gateDot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem normalized_gate_column_bound (M : Block K) (k : K) (u : K × K) (j : ℕ)
    (hj : j ≤ 16) :
    ‖gateDot u (k • chooseColumn M j)‖ ≤ 17*‖k • gateRow M u‖ := by
  rw [gateDot_smul, gateDot_column]
  convert bounded_column_row (k • gateRow M u) j hj using 2
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

def gateScale (f : O →+* K) (pos : Bool) (x : K) (h : ℕ) : K :=
  ∏ i ∈ Finset.range h, (if pos then jetPoint (f t)⁻¹ x (i+1) else jetPoint (f t) x i)⁻¹^289

noncomputable def jetGateColumn (f : O →+* K) (pos : Bool) (x : K) (h j : ℕ) : K × K :=
  gateScale f pos x h • chooseColumn ((U pos h).map (eval₂RingHom f x)) j

theorem jetGateColumn_apply (f : O →+* K) (m : Mode) (r : ℕ) (x : K) :
    jetGateColumn f m.positive x (height m r) (pick m r) =
      gateScale f m.positive x (height m r) •
        ((integralColumn m r).1.eval₂ f x, (integralColumn m r).2.eval₂ f x) := by
  unfold jetGateColumn integralColumn integralPath
  congr 1
  apply Prod.ext <;> simp [chooseColumn, Block.map]

theorem gate_height_log_radii (m : Mode) (r : ℕ) :
    ((r : ℝ)/m.slope)/2 ≤ (height m r : ℝ) ∧
      (height m r : ℝ) ≤ ((r : ℝ)/m.slope)/2+3 := by
  have hs : 0 < (m.slope : ℝ) := by cases m <;> norm_num [Mode.slope]
  have hn : 0 < 2*m.slope := by cases m <;> decide
  have h₁ := Nat.div_mul_le_self r (2*m.slope)
  have h₂ : r < (r/(2*m.slope)+1)*(2*m.slope) := by
    rw [← Nat.div_lt_iff_lt_mul hn]
    exact Nat.lt_succ_self _
  have h₁' : ((r/(2*m.slope) : ℕ) : ℝ) * (2*(m.slope:ℝ)) ≤ r := by exact_mod_cast h₁
  have h₂' : (r : ℝ) < (((r/(2*m.slope) : ℕ):ℝ)+1)*(2*(m.slope:ℝ)) := by exact_mod_cast h₂
  have he : ((r:ℝ)/m.slope)/2 = r/(2*(m.slope:ℝ)) := by ring
  rw [he, height, Nat.cast_add, Nat.cast_ofNat]
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < 2*(m.slope:ℝ))).mpr
    nlinarith
  · have h := (le_div_iff₀ (by positivity : 0 < 2*(m.slope:ℝ))).mpr h₁'
    linarith

end FibFrame.Gates
