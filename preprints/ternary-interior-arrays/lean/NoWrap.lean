module

public import IntervalLift

@[expose] public section

/-! The shift by one ternary digit leaves only the top bit of each lower word. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals
open Erdos406Runs.Witness Erdos406Runs.Restart Finset

def slope : ℕ → ℤ
  | 0 => 0
  | j+1 => slope j + 3^(2*j+1)

def Shape (J n : ℕ) (c : ℤ) (W : ℕ → ℤ) :=
  ∃ d : ℤ, ∃ b : ℕ → ℤ, ∀ j < J, (0 ≤ b j ∧ b j ≤ 1) ∧
    W (j+1) - 3*W j ≡ d + b j + slope j*c [ZMOD (3:ℤ)^n]

def HasArray (J n : ℕ) (c : ℤ) (W : ℕ → ℤ) :=
  ∃ (a p : ℕ) (x : ℤ) (e : ℕ), 1 ≤ a ∧ p+n ≤ a ∧ AtPower a e x ∧
    Cut x.toNat (2*J) p n c ∧ ∀ j ≤ J, Visible (height a+p) n (actual a e j) (W j)

lemma slopeValue (j : ℕ) : 8*slope j + 3 = (3:ℤ)^(2*j+1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [slope,show 2*(j+1)+1=2*j+1+2 by omega, pow_add _ (2*j+1) 2, ← ih]
    ring

lemma slopeStep (j : ℕ) : cc (j+1) - 3*cc j = slope j := by
  have h := slopeValue j
  rw [pow_succ, mul_comm 2 j, pow_mul, ←two] at h
  rw [nextC,←two]
  suffices e : 8 * (cc j + (2 * aa j + 1)*aa j - 3*cc j - slope j) = 0 by omega
  linear_combination -4 * four j - h

variable {J n h j : ℕ} {P S c : ℤ} {U : Rows}

lemma shapeSteps (form : Form U (2*J) h n c S) (hj : j < J) :
    ∃ z : ℤ, (U (j+1):ℤ)-3*U j =
      (U 1:ℤ)-3*U 0 + slope j*(3^h*c+S) + 3^(h+n)*z := by
  induction j with
  | zero => exact ⟨0,by simp [slope]⟩
  | succ j ih =>
    obtain ⟨z,hz⟩ := ih (by omega)
    obtain ⟨q,hq⟩ := form j (by omega)
    unfold delta drift at hq
    rw [slope]
    exact ⟨z+q,by linear_combination hz + hq⟩

lemma slopeSmall (sm : -P ≤ 3^(2*J)*S ∧ 3^(2*J)*S ≤ P)
    (hp : 0 < P) (hj : j < J) :
    -P < 8*(slope j*S) ∧ 8*(slope j*S) < P := by
  have a := slopeValue j
  have b : (3:ℤ)^(2*j+1) ≤ 3^(2*J) :=
    pow_le_pow_right₀ (by decide) (by omega)
  have l : 3 ≤ (3:ℤ)^(2*j+1) := by
    simpa only [pow_one] using (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 3)
      (show 1 ≤ 2*j+1 by omega))
  rw [←mul_assoc]
  rcases lt_trichotomy S 0 with hs|hs|hs
  · have := mul_lt_mul_of_neg_right (by omega : 8*slope j < (3:ℤ)^(2*J)) hs
    have := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ 8*slope j) hs.le
    omega
  · subst S
    simp [hp]
  · have := mul_lt_mul_of_pos_right (by omega : 8*slope j < (3:ℤ)^(2*J)) hs
    have := mul_nonneg (by omega : 0 ≤ 8*slope j) hs.le
    omega

lemma wrapCases {u v d : ℤ} (hu : -P < 2*u ∧ 2*u < P)
    (hv : -P < 2*v ∧ 2*v < P) (hd : -P < 8*d ∧ 8*d < P)
    (h : v ≡ u+d [ZMOD P]) :
    v=u+d ∨ v=u+d+P ∨ v=u+d-P := by
  obtain ⟨z,hz⟩ := h.dvd
  have hp : 0 < P := by omega
  have a : -1 ≤ z := by
    by_contra no
    have := mul_le_mul_of_nonneg_left (by omega : z ≤ -2) hp.le
    omega
  have b : z ≤ 1 := by
    by_contra no
    have := mul_le_mul_of_nonneg_left (by omega : 2 ≤ z) hp.le
    omega
  interval_cases z <;> omega

/-- A correction with absolute value below one eighth cannot wrap. The first
two corrections are in ratio 1 to 10. The others have the same sign. -/
theorem noWrap {u v w y r s f g d : ℤ}
    (hu : -P < 2*u ∧ 2*u < P) (hv : -P < 2*v ∧ 2*v < P)
    (hw : -P < 2*w ∧ 2*w < P) (hy : -P < 2*y ∧ 2*y < P)
    (hr : 2*u ≤ 2*r ∧ 2*r < 2*u+P)
    (hs : 2*v ≤ 2*s ∧ 2*s < 2*v+P)
    (sb : 0 ≤ s ∧ 2*s < P)
    (vr : 0 ≤ v-s+3*r ∧ v-s+3*r ≤ P)
    (ws : 0 ≤ w+3*s ∧ 2*(w+3*s) < 3*P)
    (hf : -P < 8*f ∧ 8*f < P) (hg : -P < 8*g ∧ 8*g < P)
    (hd : -P < 8*d ∧ 8*d < P) (rel : g=10*f)
    (sign : (0 ≤ f ∧ 0 ≤ d) ∨ (f ≤ 0 ∧ d ≤ 0))
    (eqv : v ≡ u+f [ZMOD P]) (eqw : w ≡ u+g [ZMOD P]) (eqy : y ≡ u+d [ZMOD P]) :
    y=u+d := by
  rcases wrapCases hu hy hd eqy with e|e|e
  · exact e
  · have hi : 8*u < -3*P := by linarith only [e,hy.2,hd.1]
    have hn : f ≤ 0 := by rcases sign with h|h <;> linarith only [e,h.1,h.2,hu.1,hy.2]
    have v' : -3*P < 8*v := by linarith only [hi,hr.2,vr.1,sb.1]
    have eq : v = u+f+P := by
      rcases wrapCases hu hv hf eqv with h|h|h
      · linarith only [hi,v',hn,h]
      · exact h
      · linarith only [hi,v',hn,h,hu.1,hu.2]
    have w' : 8*w < 3*P := by linarith only [eq,hu.1,hf.1,hs.1,ws.2]
    rcases wrapCases hu hw hg eqw with h|h|h
    · linarith only [rel,eq,hv.2,h,hw.1,hn]
    · linarith only [h,hg.1,hu.1,w']
    · linarith only [rel,eq,hv.2,h,hw.1,hn,hu.1,hu.2]
  · have hi : 3*P < 8*u := by linarith only [e,hy.1,hd.2]
    have hn : 0 ≤ f := by rcases sign with h|h <;> linarith only [e,h.1,h.2,hu.2,hy.1]
    have v' : 8*v < 3*P := by linarith only [hi,hr.1,vr.2,sb.2]
    have eq : v = u+f-P := by
      rcases wrapCases hu hv hf eqv with h|h|h
      · linarith only [hi,v',hn,h]
      · linarith only [hi,v',hn,h,hu.1,hu.2]
      · exact h
    have w' : -3*P < 8*w := by linarith only [eq,hu.2,hf.2,hs.2,ws.1]
    rcases wrapCases hu hw hg eqw with h|h|h
    · linarith only [rel,eq,hv.1,h,hw.2,hn]
    · linarith only [rel,eq,hv.1,h,hw.2,hn,hu.1,hu.2]
    · linarith only [h,hg.2,hu.2,w']

end Erdos406Runs.Intervals
