module

public import classify.Complete
public import review.spec.Claim

public section

open Polynomial Real
namespace SpecCheck

theorem first (A B : ℕ) (S : ℤ[X]) (c : ℤ)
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
       (A=3 ∧ B=2 → r=19/6) ∧ (A=4 ∧ B=4 → r=22/7)) :=
  Dalzell.first Dalzell.middle A B S c eq

theorem minimizer (A B : ℕ) (S : ℤ[X]) (c : ℤ) (r : ℚ)
    (eq : X^A * (1-X)^B = (1+X^2)*S + C c)
    (hr : (r : ℝ) = -4 * (∫ x in (0:ℝ)..1, aeval x S) / c) :
    (7:ℝ)^2 * |π - 22/7| ≤ (r.den:ℝ)^2 * |π - (r:ℝ)| ∧
    ((7:ℝ)^2 * |π - 22/7| = (r.den:ℝ)^2 * |π - (r:ℝ)| ↔ A=4 ∧ B=4) :=
  Dalzell.minimizer Dalzell.middle A B S c r eq hr

theorem convergents (r : ℚ) :
    ((∃ (A B : ℕ) (S : ℤ[X]) (c : ℤ), X^A * (1-X)^B = (1+X^2)*S + C c ∧
       c ≠ 0 ∧ (r:ℝ) = -4 * (∫ x in (0:ℝ)..1, aeval x S) / c) ∧
       (∃ n, (GenContFract.of π).convs n = (r:ℝ))) ↔ r=3 ∨ r=22/7 :=
  Dalzell.convergents Dalzell.middle r

theorem second (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ E O : ℚ, 0 < E ∧ 0 < O ∧
      (∫ x : ℝ in 0..1, x^a * (1-x)^b / √(1-x^2)) =
        (-1:ℝ)^a * ((E:ℝ) * (π/2) - (O:ℝ)) ∧
      (let r := 2 * O / E
       let P := (r.den:ℝ)^2 * |π - (r:ℝ)|
       (P ≤ 1 ↔ a=1 ∧ b=1) ∧ (a=1 ∧ b=1 → r=4) ∧
       ¬ (∃ n, (GenContFract.of π).convs n = (r:ℝ)) ∧
       (16/9:ℝ)^(a+b) / (8*((a+b : ℕ) + 1 : ℝ)^9) < P) :=
  Dalzell.second a b ha hb

end SpecCheck
