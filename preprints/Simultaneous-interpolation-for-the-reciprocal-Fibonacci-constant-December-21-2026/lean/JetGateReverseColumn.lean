module

public import JetGateEval

@[expose] public section

open Polynomial
open scoped goldenRatio

namespace FibFrame.Gates

open Packed Thin FibonacciMass

theorem normalized_gate_column_entries {K : Type*} [NormedField K]
    (M : Block K) (g : K) (j : ℕ) (hj : j ≤ 16) {A : ℝ}
    (h : ∀ v : K × K, ‖g • gateRow M v‖ ≤ A*‖v‖) :
    let u := g • chooseColumn M j
    ‖u.1‖ ≤ 17*A ∧ ‖u.2‖ ≤ 17*A := by
  have h₁ := (normalized_gate_column_bound M g (1,0) j hj).trans
    (mul_le_mul_of_nonneg_left (h (1,0)) (by norm_num))
  have h₂ := (normalized_gate_column_bound M g (0,1) j hj).trans
    (mul_le_mul_of_nonneg_left (h (0,1)) (by norm_num))
  simpa only [gateDot, one_mul, zero_mul, zero_add, add_zero, Prod.norm_def, norm_one,
    norm_zero, max_eq_left zero_le_one, max_eq_right zero_le_one, mul_one] using And.intro h₁ h₂

theorem reverse_circle_columns :
    ∃ S B C : ℝ, 2 ≤ S ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (m : Mode) (r : ℕ), m.positive = false →
      let s := (r : ℝ)/m.slope
      S ≤ s → ∀ x : ℂ, ‖x‖ = Real.exp (-jetPhiLog*s) →
      let u := jetGateColumn plusOrderComplex false x (height m r) (pick m r)
      let A := B*Real.exp (289*jetPhiLog*s^2/4+C*s)
      ‖u.1‖ ≤ A ∧ ‖u.2‖ ≤ A ∧
        ‖u.2-negativeJetTrunc s x*u.1‖ ≤ B*Real.exp ((289-389)*jetPhiLog*s^2/4+C*s) := by
  obtain ⟨S,B,C,hS,hB,hC,h⟩ := reverse_circle_rows
  refine ⟨S,17*B,C,hS,by positivity,hC,?_⟩
  intro m r _ s hs x hx
  have hh := gate_height_log_radii m r
  obtain ⟨hr,hall⟩ := h s hs x hx (height m r) hh.1 hh.2
  let M := (U false (height m r)).map (eval₂RingHom plusOrderComplex x)
  let g := gateScale plusOrderComplex false x (height m r)
  let j := pick m r
  have hu := normalized_gate_column_entries M g j (pick_le m r) hall
  have hv := (normalized_gate_column_bound M g (-negativeJetTrunc s x,1) j (pick_le m r)).trans
    (mul_le_mul_of_nonneg_left hr (by norm_num))
  have hv' : ‖(g • chooseColumn M j).2-negativeJetTrunc s x*(g • chooseColumn M j).1‖ ≤
      (17*B)*Real.exp ((289-389)*jetPhiLog*s^2/4+C*s) := by
    simpa only [gateDot, neg_mul, one_mul, add_comm, ← sub_eq_add_neg, mul_assoc] using hv
  exact ⟨by simpa only [mul_assoc, jetGateColumn, M, g, j] using hu.1, by simpa only [mul_assoc, jetGateColumn, M, g, j] using hu.2, hv'⟩

end FibFrame.Gates
