module

public import IndexDoubleLong
public import IndexRankRanges

@[expose] public section

namespace FibFrame

/-- The exact arithmetic used at the fifth crossing family. The parameter
u is an offset in the slope-seven normalization, and 7D is its only
possible zero. -/
theorem indexDouble_den_exclusions (d r D H J : ℕ) (w : ℤ)
    (hd : 100 ≤ d) (hD : D ≤ 2*r ∧ 2*r ≤ D+1)
    (hJ : 2 ≤ J ∧ J ≤ 17 ∧ (J : ℤ)=8*D-d)
    (hH : D=2*H+20 ∨ D=2*H+21)
    (hw : w=2*d-2*D) :
    (∀ u : ℕ, 0 < u → u ≤ 14*r → u ≠ 7*D →
        ¬ (2*(d : ℤ)) ∣ (7*w+2*u)) ∧
    (∀ u : ℤ, -2*(H : ℤ)+1 ≤ u → u ≤ 0 →
        ¬ (2*(d : ℤ)) ∣ (7*w+2*u)) ∧
    (∀ u : ℤ, 14*(r : ℤ)+1 ≤ u → u ≤ 16*(r : ℤ)-2*H →
        ¬ (2*(d : ℤ)) ∣ (7*w+2*u)) := by
  refine ⟨?_,?_,?_⟩
  · intro u h₁ h₂ hne
    by_cases hu : u < 7*D
    · apply indexNoRankBetween d 6 _ (by omega) <;> omega
    · apply indexNoRankBetween d 7 _ (by omega) <;> omega
  · intro u h₁ h₂
    apply indexNoRankBetween d 6 _ (by omega) <;> omega
  · intro u h₁ h₂
    apply indexNoRankBetween d 7 _ (by omega) <;> omega

theorem indexDouble_g_exclusions (d r D J : ℕ) (w : ℤ)
    (hd : 100 ≤ d) (hD : D ≤ 2*r ∧ 2*r ≤ D+1)
    (hJ : 2 ≤ J ∧ J ≤ 17 ∧ (J : ℤ)=8*D-d)
    (hw : w=2*d-2*D) :
    ∀ k : ℕ, k < r → let u := w+4*k
      (¬ (2*(d : ℤ)) ∣ (-2*u-2)) ∧ (¬ (2*(d : ℤ)) ∣ (-2*u-6)) ∧
        (¬ (2*(d : ℤ)) ∣ (-u-((d : ℤ)+2))) ∧ (¬ (2*(d : ℤ)) ∣ (-u-((d : ℤ)+4))) := by
  intro k hk
  dsimp
  refine ⟨?_,?_,?_,?_⟩
  · apply indexNoRankBetween d (-2) _ (by omega) <;> omega
  · by_cases h : w+4*k ≤ 2*(d : ℤ)-4
    · apply indexNoRankBetween d (-2) _ (by omega) <;> omega
    · apply indexNoRankBetween d (-3) _ (by omega) <;> omega
  · apply indexNoRankBetween d (-2) _ (by omega) <;> omega
  · apply indexNoRankBetween d (-2) _ (by omega) <;> omega

end FibFrame
