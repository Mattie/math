module

public import RectangleBijection

@[expose] public section

/-! Counts of actual rectangles for a specified coefficient and for the union. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals
open Erdos406Runs.Witness Erdos406Runs.Restart Finset

abbrev Fixed (J n : ℕ) (c : ℤ) := {w : ArrayWords J n // HasArray J n c (row w)}
abbrev All (J n : ℕ) := {w : ArrayWords J n // ∃ c, HasArray J n c (row w)}

theorem codes (J n : ℕ) :
    Nat.card (Code J n) = 3^(2*n) * (2^J-1) := by
  have h : Nat.card (Choices J) = 2^J-1 := by
    unfold Choices
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl (fun x : Fin J → Bool => x = fun _ => true)]
    simp
  unfold Code Digit
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fin,h,←mul_assoc,←pow_add,two_mul]

variable {J n : ℕ}

theorem fixedCount (hj : 3 ≤ J) (hn : 0 < n) (c : ℤ) :
    Nat.card (Fixed J n c) = 3^(2*n) * (2^J-1) := by
  let f : Code J n → Fixed J n c :=
    fun k => ⟨encode c k,(rectangles hj hn).mpr (codeShape c k)⟩
  have bij : Function.Bijective f := by
    constructor
    · intro i j h
      exact encodeInjective hn c (congrArg Subtype.val h)
    · intro w
      obtain ⟨k,h⟩ := codeOnto (by omega) w.val (mustFit hj w.property)
      exact ⟨k, Subtype.ext h⟩
  exact (Nat.card_congr (Equiv.ofBijective f bij)).symm.trans (codes J n)

theorem allCount (hj : 3 ≤ J) (hn : 0 < n) :
    Nat.card (All J n) = 3^(3*n-1) * (2^J-1) := by
  let f : Digit (n-1) × Code J n → All J n :=
    fun p => ⟨encode p.1.val p.2,p.1.val,(rectangles hj hn).mpr (codeShape p.1.val p.2)⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨a,i⟩ ⟨b,j⟩ h
      have e : encode a.val i = encode b.val j := congrArg Subtype.val h
      have r := codeShape a.val i
      rw [e] at r
      have eq : a=b := finEq (readThree (by omega) hn r (codeShape b.val j)
        (fun _ _ => Int.ModEq.refl _))
      subst b
      exact Prod.ext rfl (encodeInjective hn a.val e)
    · intro w
      obtain ⟨c,h⟩ := w.property
      let a := reduce (n-1) c
      have ok : Shape J n a.val (row w.val) :=
        (mustFit hj h).adjust hn (reduced _ _).symm
      obtain ⟨k,r⟩ := codeOnto (by omega) w.val ok
      exact ⟨(a,k),Subtype.ext r⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_prod,codes]
  unfold Digit
  rw [Nat.card_fin,←mul_assoc,←pow_add,show n-1+2*n=3*n-1 by omega]

end Erdos406Runs.Intervals
