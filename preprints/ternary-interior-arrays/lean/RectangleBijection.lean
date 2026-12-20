module

public import RectangleCode

@[expose] public section

/-! Unique representation of each admissible rectangle. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals
open Erdos406Runs.Witness Erdos406Runs.Restart Finset

variable {J n : ℕ} {c : ℤ}

lemma encodeInjective (hn : 0 < n) (c : ℤ) :
    Function.Injective (encode (J:=J) (n:=n) c) := by
  intro k l h
  have e (j : ℕ) (hj : j ≤ J) : raw c k j ≡ raw c l j [ZMOD (3:ℤ)^n] := by
    have a := (encodeRow c k hj).symm
    rw [h] at a
    exact a.trans (encodeRow c l hj)
  have h0 : k.1=l.1 := finEq (e 0 (Nat.zero_le _))
  have h1 : k.2.1=l.2.1 ∧ k.2.2=l.2.2 := by
    apply canonical hn
    intro i hi
    have r := e (i+1) hi
    rw [raw,raw] at r
    have q := Int.ModEq.add_right_cancel' _ r
    rw [add_assoc,add_assoc (3*raw c l i)] at q
    exact Int.ModEq.add_left_cancel ((e i hi.le).mul_left 3) q
  exact Prod.ext h0 (Prod.ext h1.1 h1.2)

lemma chooseBits {W : ℕ → ℤ} (h : Shape J n c W) (pos : 0 < J) :
    ∃ (d : Digit n) (b : Choices J), ∀ j < J,
      W (j+1)-3*W j ≡ d.val + symbol b j + slope j*c [ZMOD (3:ℤ)^n] := by
  obtain ⟨d,b,h⟩ := h
  by_cases zero : ∃ j < J, b j = 0
  · let B : Fin J → Bool := fun i => decide (b i.val = 1)
    have ne : B ≠ fun _ => true := by
      obtain ⟨j,hj,h0⟩ := zero
      intro bad
      have val := congrFun bad ⟨j,hj⟩
      simp [B,h0] at val
    refine ⟨reduce n d,⟨B,ne⟩,?_⟩
    intro j hj
    have r := (h j hj).1
    have eq : symbol ⟨B,ne⟩ j = b j := by
      simp [symbol,hj,B,Paired.digit]
      split <;> omega
    rw [eq]
    exact (h j hj).2.trans (((reduced n d).symm.add_right _).add_right _)
  · have ne : (fun _ : Fin J => false) ≠ fun _ => true := by
      intro bad
      exact Bool.false_ne_true (congrFun bad ⟨0,pos⟩)
    refine ⟨reduce n (d+1),⟨fun _ => false,ne⟩,?_⟩
    intro j hj
    have r := (h j hj).1
    have t : b j ≠ 0 := fun eq => zero ⟨_,hj,eq⟩
    have eq := (h j hj).2
    rw [show b j=1 by omega] at eq
    simpa [symbol,hj,Paired.digit] using eq.trans ((reduced n (d+1)).symm.add_right _)

lemma codeOnto (hj : 0 < J) (w : ArrayWords J n) (h : Shape J n c (row w)) :
    ∃ k : Code J n, encode c k = w := by
  obtain ⟨d,b,e⟩ := chooseBits h hj
  let k : Code J n := (reduce n (row w 0),d,b)
  have eq (i : ℕ) (hi : i ≤ J) :
      raw c k i ≡ row w i [ZMOD (3:ℤ)^n] := by
    induction i with
    | zero => exact reduced _ _
    | succ i ih =>
      have a := ((ih (by omega)).mul_left 3).add (e i hi).symm
      rw [raw]
      change 3*raw c k i + (d.val:ℤ) + symbol b i + slope i*c ≡ _ [ZMOD _]
      rw [add_assoc,add_assoc,←add_assoc (d.val:ℤ)]
      rwa [show 3*row w i+(row w (i+1)-3*row w i) = row w (i+1) by ring] at a
  refine ⟨k,?_⟩
  funext i
  have e' := (encodeRow c k (Nat.le_of_lt_succ i.isLt)).trans
    (eq _ (Nat.le_of_lt_succ i.isLt))
  simp only [row,i.isLt,↓reduceDIte,Fin.eta] at e'
  exact finEq e'

end Erdos406Runs.Intervals
