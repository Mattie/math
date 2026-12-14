module

public import MoveBand

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p n B m D H : ℕ} [Fact p.Prime]

noncomputable def factor (n B D : ℕ) := (penalty (n+2) (2*(2*(B+D))+1))^(3*n+3)

set_option maxHeartbeats 500000 in
/-- Polynomial form of (4). The distance is measured after multiplying
the Laurent difference through by X^H, an isometry at radius one. -/
theorem local_estimate (g : Fin (n+1) → (PadicComplex p)[X]) (f : (PadicComplex p)[X])
    (J : Fin (n+1) → ℕ) (hJ : ∀ i, J i ≤ B) (hM : ‖minor g J‖ = 1)
    (hB : 1 ≤ B) (hm : 2^(n+1)*B < m)
    (hg : ∀ i, gn 1 (g i) ≤ 1) (hf : gn 1 f = 1)
    (hd : ∀ i, (g i).natDegree ≤ B) (hw : Window m B f)
    (hH : 0 < H) (h1 : H ≤ m+D) (h2 : m ≤ H+D)
    (hmin : FloorNorm p m (2^(n+1)*B) ‖(H:PadicComplex p)‖) :
    let w := gn 1 (initial (appendCol g f))
    ‖(H:PadicComplex p)‖ ≤ factor n B D * w ∧
      ∃ c : Fin (n+1) → PadicComplex p, (∀ i, ‖c i‖ ≤ 1) ∧
        gn 1 (f-X^H * lin g c) ≤ factor n B D * w := by
  intro w
  obtain ⟨F,hF,hdeg,hgn⟩ := recenter f hw h1 h2 hf
  let a := B+D
  let G := fun i => X^a*g i
  let I := fun i => J i+a
  have hi (i) : I i ≤ 2*a := by unfold I a;have := hJ i;omega
  have hmg : ‖minor G I‖ = 1 := by rw [move_minor];exact hM
  have hG (i) : gn 1 (G i) ≤ 1 := by
    rw [show G i = X^a * g i from rfl,gn_mul one_pos,gn_pow one_pos,gn_X,one_pow,one_mul]
    exact hg i
  have hgd (i) : (G i).natDegree ≤ 2*a := by
    apply natDegree_mul_le.trans
    rw [natDegree_X_pow];unfold a;have := hd i;omega
  have he : gn 1 (initial (appendCol G (X^H*F))) = w := by
    rw [← hF];exact move_append g a f
  let γ := ‖(H:PadicComplex p)‖
  have hγ : 0 ≤ γ := norm_nonneg _
  have hsm : γ^(n+1) ≤ penalty (n+1) (2*a)*gn 1 (initial (appendCol G (X^H*F))) := by
    rw [he]
    have hlow := window_lower g f hB hm hd hw hγ hmin
    rw [hf,mul_one] at hlow
    have ha := unit_minor_lower hJ hM
    have hw0 : 0 ≤ w := gn_nonneg one_pos _
    calc
      _ ≤ γ^(n+1)*(penalty (n+1) B*gn 1 (initial g)) :=
        le_mul_of_one_le_right (pow_nonneg hγ (n+1)) ha
      _ = penalty (n+1) B*(γ^(n+1)*gn 1 (initial g)) := mul_left_comm _ _ _
      _ ≤ penalty (n+1) B*w := mul_le_mul_of_nonneg_left hlow (penalty_pos _ _).le
      _ ≤ _ := mul_le_mul_of_nonneg_right (penalty_mono (le_refl (n+1)) (show B ≤ 2*a by unfold a;omega)) hw0
  obtain ⟨hval,c,hc,hc'⟩ := exceptional hH hi hmg hG hgn hgd hdeg hsm
  rw [he] at hval hc'
  unfold factor
  refine ⟨hval.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (penalty_one (n+2) (2*(2*a)+1)) (show 3*n+2 ≤ 3*n+3 by omega)) (gn_nonneg one_pos _)),c,hc,?_⟩
  have hmul : X^a*(f-X^H*lin g c) = X^H*(F-lin G c) := by
    rw [mul_sub,hF,mul_sub,show lin G c = X^a*lin g c from move_lin g a c]
    ring
  have hnorm := congrArg (gn 1) hmul
  simp only [gn_mul one_pos,gn_pow one_pos,gn_X,one_pow,one_mul] at hnorm
  exact hnorm.trans_le hc'

#print axioms local_estimate
end Multiplicity
