module

public import classify.Headline
public import classify.finite.Final
public import classify.Degrees0
public import classify.Degrees1
public import classify.Degrees2
public import classify.Degrees3
public import classify.Degrees4
public import classify.Degrees5
public import classify.Degrees6
public import classify.Degrees7
public import classify.Degrees8
public import classify.Degrees9
public import classify.Degrees10
public import classify.Degrees11
public import classify.Degrees12
public import classify.Degrees13

@[expose] public section

namespace Dalzell

theorem covered : PiSmall.cover 12 6300 :=
  PiSmall.join PiSmall.degrees0 (
    PiSmall.join PiSmall.degrees1 (
    PiSmall.join PiSmall.degrees2 (
    PiSmall.join PiSmall.degrees3 (
    PiSmall.join PiSmall.degrees4 (
    PiSmall.join PiSmall.degrees5 (
    PiSmall.join PiSmall.degrees6 (
    PiSmall.join PiSmall.degrees7 (
    PiSmall.join PiSmall.degrees8 (
    PiSmall.join PiSmall.degrees9 (
    PiSmall.join PiSmall.degrees10 (
    PiSmall.join PiSmall.degrees11 (
    PiSmall.join PiSmall.degrees12 (
    PiSmall.degrees13)))))))))))))

theorem middle : Mid := by
  intro A b S c hlo hhi eq
  by_cases h : 6300 ≤ A+2*b
  · exact PiFractions.finite_bulk_excludes h hhi eq
  · obtain ⟨m,hm,ht⟩ := covered _ hlo (by omega)
    exact PiSmall.test_sound hlo rfl eq hm ht

end Dalzell
