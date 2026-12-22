module

public import classify.Combine

@[expose] public section

noncomputable section
namespace Dalzell
open Polynomial Real PiFractions

theorem first (cert : Mid) (A B : ℕ) (S : ℤ[X]) (c : ℤ)
    (eq : X^A * (1-X)^B = (1+X^2)*S + C c) :
    c ≠ 0 ∧ ∃ r : ℚ, (r : ℝ) = -4 * (∫ x in (0:ℝ)..1, aeval x S) / c ∧
      π - (r:ℝ) = 4 / (c:ℝ) * (∫ x in (0:ℝ)..1, x^A * (1-x)^B / (1+x^2)) ∧
      (let P := (r.den:ℝ)^2 * |π - (r:ℝ)|
       (P ≤ 1 ↔ (A=1 ∧ B=2 ∧ r=3) ∨ (A=2 ∧ B=0 ∧ r=4) ∨
          (A=3 ∧ B=2 ∧ r=19/6) ∨ (A=4 ∧ B=4 ∧ r=22/7)) ∧
       ((∃ n, (GenContFract.of π).convs n = (r:ℝ)) ↔ (A=1 ∧ B=2) ∨ (A=4 ∧ B=4)) ∧
       (A=4 ∧ B=4 → P < 1/10) ∧ (¬ (A=4 ∧ B=4) → 1/10 < P) ∧
       (4000000 ≤ A+B → exp (((A+B:ℕ):ℝ)/100) < P) ∧
       (A=1 ∧ B=2 → r=3) ∧ (A=2 ∧ B=0 → r=4) ∧
       (A=3 ∧ B=2 → r=19/6) ∧ (A=4 ∧ B=4 → r=22/7)) := by
  have he := ((PiDyadicParity.constant_remainder_iff A B).mp ⟨S,c,eq⟩).1
  obtain ⟨b,rfl⟩ : ∃ b, B = 2*b := ⟨B/2, by omega⟩
  obtain ⟨hc,hr,hi⟩ := integral_value eq
  refine ⟨hc, fraction (A+2*b) S.coeff c, hr, hi, ?_⟩
  have h := reduced cert eq
  simp only [show 2*b=2 ↔ b=1 by omega, show 2*b=0 ↔ b=0 by omega,
    show 2*b=4 ↔ b=2 by omega]
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,(fun hl => large_degree hl eq),initial_values eq⟩

theorem minimizer (cert : Mid) (A B : ℕ) (S : ℤ[X]) (c : ℤ) (r : ℚ)
    (eq : X^A * (1-X)^B = (1+X^2)*S + C c)
    (hr : (r : ℝ) = -4 * (∫ x in (0:ℝ)..1, aeval x S) / c) :
    (7:ℝ)^2 * |π - 22/7| ≤ (r.den:ℝ)^2 * |π - (r:ℝ)| ∧
    ((7:ℝ)^2 * |π - 22/7| = (r.den:ℝ)^2 * |π - (r:ℝ)| ↔ A=4 ∧ B=4) := by
  obtain ⟨_,s,hs,_,h⟩ := first cert A B S c eq
  have hrs : r = s := Rat.cast_injective (hr.trans hs.symm)
  subst s
  have best : (7:ℝ)^2 * |π - 22/7| < 1/10 := by
    have e := PiDyadicParity.quotient_identity (A:=4) (b:=2) (by decide)
    have hb := (reduced cert e).2.2.1 ⟨rfl,rfl⟩
    rw [(initial_values e).2.2.2 ⟨rfl,rfl⟩] at hb
    unfold score at hb
    rw [show (22/7 : ℚ).den = 7 by decide +kernel] at hb
    push_cast at hb
    exact hb
  by_cases ha : A=4 ∧ B=4
  · have hv := h.1.mp (le_trans (h.2.2.1 ha).le (by norm_num))
    have he : r=22/7 := by rcases hv with h'|h'|h'|h' <;> first | exact h'.2.2 | omega
    rw [he, show (22/7 : ℚ).den = 7 by decide +kernel]
    push_cast
    exact ⟨le_rfl, iff_of_true rfl ha⟩
  · have ht := lt_trans best (h.2.2.2.1 ha)
    exact ⟨ht.le, iff_of_false ht.ne ha⟩

end Dalzell
