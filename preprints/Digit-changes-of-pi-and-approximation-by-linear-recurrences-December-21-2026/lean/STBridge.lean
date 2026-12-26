import STForms
import STRational
import STTwo

/-! The gain from the 2-adic coordinate forms pays for every power of two
in both blocks, including the common shift n. -/

noncomputable section

namespace BinaryRank.Shift

theorem product_bound {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (x : ℝ) (f : A → B) (R : A → B → ℚ) (q : ℕ) (p : ℤ) (n : ℕ) (u : B → ℕ) (z : ℝ)
    (hr : ∀ i, ∑ j, (R i j : ℝ) * 2^(u j) = z * 2^(u (f i))) :
    (∏ d, ‖(forms x f R).mulVec (fun j => (point f q p n u j : ℂ)) d‖ *
      ‖(point f q p n u d : PadicAlgCl 2)‖) ≤
      (q:ℝ)^Fintype.card B * |(q:ℝ) * 2^n * (x - z) - p|^Fintype.card A := by
  let err := |(q:ℝ) * 2^n * (x - z) - p|
  let weight : B ⊕ A → ℝ := Sum.elim (fun _ => (q:ℝ)) (fun _ => err)
  refine le_trans (b := ∏ d, weight d) ?_ ?_
  · apply Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rintro (j | i) _
    · rw [left_norm]
      simpa only [weight, point, Sum.elim_inl, pow_add, mul_assoc, mul_one] using
        mul_le_mul_of_nonneg_left (two_cancel q (n + u j)) (Nat.cast_nonneg (α := ℝ) q)
    · rw [right_norm x f R q p n u z i (hr i)]
      simpa only [err, weight, point, Sum.elim_inr, mul_assoc, mul_one] using
        mul_le_mul_of_nonneg_left (two_cancel p (u (f i))) (abs_nonneg ((q:ℝ) * 2^n * (x - z) - p))
  · simp [Fintype.prod_sum_type, weight, err]

/-- Any coefficient field with the integer Subspace Theorem gives the
binary-shift criterion for every one of its real elements. -/
theorem binary_of_integer {F : Subfield ℂ} (hst : IntegerST F)
    {x : ℝ} (hx : (x:ℂ) ∈ F) : BinaryST x := by
  classical
  intro A B _ _ _ _ f hf R K
  have hd : 2 ≤ Fintype.card (B ⊕ A) := by
    rw [Fintype.card_sum]
    exact Nat.add_le_add (Fintype.card_pos (α := B)) (Fintype.card_pos (α := A))
  let ε : ℝ := ((↑(3*K+1 : ℕ) : ℝ)⁻¹)
  obtain ⟨V, hv, hcover⟩ := at_two hst _ hd (forms x f R) (independent x f R)
    (entries hx f R) ε (by dsimp [ε]; positivity)
  choose c hc hvanish using fun W : ↥V => annihilator W.1 (hv _ W.2)
  refine ⟨V.attach.image (fun W => pair f (c W)), ?_, ?_⟩
  · intro w hw
    obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp hw
    exact pair_ne_zero hf (hc W)
  intro M q p n u z _ hq hQ hp hn hu hr herr
  have hne := point_ne_zero f p n u hq
  have hbound := product_bound x f R q p n u z hr
  have hsmall := threshold (norm_pos_iff.mpr hne) (point_height f hQ hp hn hu)
    (by rw [← mul_assoc]; exact herr :
      (2:ℝ)^M * ((q:ℝ)^Fintype.card B * |(q:ℝ) * 2^n * (x - z) - p|^Fintype.card A) ≤ 1)
  obtain ⟨W, hw, hw'⟩ := hcover _ hne (hbound.trans hsmall)
  let W' : ↥V := ⟨W, hw⟩
  exact ⟨pair f (c W'), Finset.mem_image.mpr ⟨W', Finset.mem_attach _ _, rfl⟩,
    pair_equation f q p n u _ (hvanish W' _ hw')⟩

end BinaryRank.Shift

#check BinaryRank.Shift.binary_of_integer
#print axioms BinaryRank.Shift.binary_of_integer
