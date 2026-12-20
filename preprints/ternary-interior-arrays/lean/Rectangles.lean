module

public import Guard

@[expose] public section

/-! Complete visible rectangles and recovery of the coefficient. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals
open Erdos406Runs.Witness Erdos406Runs.Restart Finset

variable {J n : ℕ} {c c' : ℤ} {W V : ℕ → ℤ}

/-- For the fixed first residue all visible rectangles satisfying the rule occur. -/
theorem allArrays (hn : 0 < n) (J : ℕ) :
    ∃ a p : ℕ, a ≤ 9900*(n+3*J+6)*(208*n)^4+2 ∧
    ∀ c : ℤ, ∃ x : ℤ, Interior a p J n x c ∧
      ∀ W, Shape J n c W → ∀ N : ℕ, ∃ e > N, AtPower a e x ∧
        ∀ j ≤ J, Visible (height a+p) n (actual a e j) (W j) := by
  obtain ⟨a,p,b,h⟩ := construct hn J J
  refine ⟨a,p+J,?_,?_⟩
  · rw [show n+3*J+6=span J (J+n) by unfold span; omega]
    exact b
  intro c
  obtain ⟨x,hx,r⟩ := h c
  exact ⟨x,shiftCut hx,fun W pass => guarded r pass⟩

theorem rectangles (hj : 3 ≤ J) (hn : 0 < n) :
    HasArray J n c W ↔ Shape J n c W := by
  refine ⟨mustFit hj,?_⟩
  intro h
  obtain ⟨a,p,_,all⟩ := allArrays hn J
  obtain ⟨x,ok,hx⟩ := all c
  obtain ⟨e,_,u,v⟩ := hx W h 0
  exact ⟨a,p,x,e,by have := ok.1.1; omega,ok.2.1,u,ok.2.2,v⟩

lemma slopeDiv (j : ℕ) : 3 ∣ slope j := by
  induction j with
  | zero => exact dvd_zero _
  | succ j ih =>
    rw [slope,pow_succ]
    exact dvd_add ih (dvd_mul_left _ _)

lemma sameSlope (hn : 0 < n) (hc : c ≡ c' [ZMOD (3:ℤ)^(n-1)]) (j : ℕ) :
    slope j*c ≡ slope j*c' [ZMOD (3:ℤ)^n] := by
  obtain ⟨i,e⟩ := slopeDiv j
  have h := (hc.mul_left i).mul_left' (c:=3)
  rwa [←pow_succ',Nat.sub_add_cancel hn,←mul_assoc,←mul_assoc,←e] at h

lemma Shape.adjust (h : Shape J n c W) (hn : 0 < n)
    (hc : c ≡ c' [ZMOD (3:ℤ)^(n-1)]) : Shape J n c' W := by
  obtain ⟨d,b,k⟩ := h
  exact ⟨d,b,fun j hj => ⟨(k j hj).1,(k j hj).2.trans ((sameSlope hn hc j).add_left _)⟩⟩

lemma difference (hj : 2 ≤ J) (h : Shape J n c W) :
    ∃ b : ℤ, -1 ≤ b ∧ b ≤ 1 ∧
      W 2 - 3*W 1 - (W 1-3*W 0) ≡ b + 3*c [ZMOD (3:ℤ)^n] := by
  obtain ⟨d,b,k⟩ := h
  obtain ⟨h0,e⟩ := k 0 (by omega)
  obtain ⟨h1,f⟩ := k 1 (by omega)
  refine ⟨b 1-b 0,by omega,by omega,?_⟩
  convert f.sub e using 1
  norm_num [slope]
  ring

theorem readThree (hj : 2 ≤ J) (hn : 0 < n) (h : Shape J n c W)
    (k : Shape J n c' V) (eq : ∀ j ≤ 2, W j ≡ V j [ZMOD (3:ℤ)^n]) :
    c ≡ c' [ZMOD (3:ℤ)^(n-1)] := by
  obtain ⟨b,l,u,e⟩ := difference hj h
  obtain ⟨b',l',u',e'⟩ := difference hj k
  have same := ((eq 2 le_rfl).sub ((eq 1 (by decide)).mul_left 3)).sub
    ((eq 1 (by decide)).sub ((eq 0 (by decide)).mul_left 3))
  have a := (e.symm.trans same).trans e'
  have s := a.of_dvd (pow_dvd_pow (3:ℤ) (show 1 ≤ n from hn))
  change (b+3*c)%3 = (b'+3*c')%3 at s
  have bb : b=b' := by omega
  subst b'
  have r := Int.ModEq.add_left_cancel' _ a
  rw [show (3:ℤ)^n=3*3^(n-1) by rw [←pow_succ',Nat.sub_add_cancel hn]] at r
  exact Int.ModEq.mul_left_cancel' (by decide : (3:ℤ)≠0) r

theorem distinguish (hj : 3 ≤ J) (hn : 0 < n) (h : HasArray J n c W) :
    HasArray J n c' W ↔ c ≡ c' [ZMOD (3:ℤ)^(n-1)] := by
  have k := mustFit hj h
  rw [rectangles hj hn]
  exact ⟨fun t => readThree (by omega) hn k t (fun _ _ => Int.ModEq.refl _),
    k.adjust hn⟩

end Erdos406Runs.Intervals
