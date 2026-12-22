module

public import classify.Results

@[expose] public section

noncomputable section
namespace Dalzell
open Polynomial Real PiFractions

theorem convergents (cert : Mid) (r : ℚ) :
    ((∃ (A B : ℕ) (S : ℤ[X]) (c : ℤ), X^A * (1-X)^B = (1+X^2)*S + C c ∧
       c ≠ 0 ∧ (r:ℝ) = -4 * (∫ x in (0:ℝ)..1, aeval x S) / c) ∧
       (∃ n, (GenContFract.of π).convs n = (r:ℝ))) ↔ r=3 ∨ r=22/7 := by
  constructor
  · rintro ⟨⟨A,B,S,c,eq,_,hr⟩,ho⟩
    obtain ⟨_,s,hs,_,h⟩ := first cert A B S c eq
    have hrs : r=s := Rat.cast_injective (hr.trans hs.symm)
    subst s
    have hl := h.1.mp (PiConvs.bound (r:=r) ho).le
    have ha := h.2.1.mp ho
    rcases hl with h'|h'|h'|h'
    · exact .inl h'.2.2
    · omega
    · omega
    · exact .inr h'.2.2
  · rintro (rfl|rfl)
    · have e := PiDyadicParity.quotient_identity (A:=1) (b:=1) (by decide)
      have h := integral_value e
      refine ⟨⟨1,2,_,_,e,h.1,?_⟩, PiConvs.three⟩
      exact (initial_values e).1 ⟨rfl,rfl⟩ ▸ h.2.1
    · have e := PiDyadicParity.quotient_identity (A:=4) (b:=2) (by decide)
      have h := integral_value e
      refine ⟨⟨4,4,_,_,e,h.1,?_⟩, PiConvs.twentyTwo⟩
      exact (initial_values e).2.2.2 ⟨rfl,rfl⟩ ▸ h.2.1

theorem second (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ E O : ℚ, 0 < E ∧ 0 < O ∧
      (∫ x : ℝ in 0..1, x^a * (1-x)^b / √(1-x^2)) =
        (-1:ℝ)^a * ((E:ℝ) * (π/2) - (O:ℝ)) ∧
      (let r := 2 * O / E
       let P := (r.den:ℝ)^2 * |π - (r:ℝ)|
       (P ≤ 1 ↔ a=1 ∧ b=1) ∧ (a=1 ∧ b=1 → r=4) ∧
       ¬ (∃ n, (GenContFract.of π).convs n = (r:ℝ)) ∧
       (16/9:ℝ)^(a+b) / (8*((a+b : ℕ) + 1 : ℝ)^9) < P) :=
  by
    obtain ⟨he,ho,hj,hp,hn,hl⟩ := PiWallis.second a b ha hb
    have h4 : a=1 ∧ b=1 → PiWallis.r a b = 4 := by
      rintro ⟨rfl,rfl⟩
      decide +kernel
    refine ⟨PiWallis.W a b 0, PiWallis.W a b 1, he, ho, hj, ?_, h4, hn, hl⟩
    exact ⟨fun h => ⟨(hp.mp h).1,(hp.mp h).2.1⟩, fun h => hp.mpr ⟨h.1,h.2,h4 h⟩⟩

end Dalzell
