import SparseBounds

/-!
Approximation of an irrational number by a rational and a bounded number
of binary shifts. The coefficients in the finite family of rational
hyperplanes are fixed before the varying integer point is chosen.
-/

namespace BinaryRank
open Filter
open scoped Classical

theorem sparseLower_of_binaryST {x : ℝ} (hst : BinaryST x) (hx : Irrational x) :
    SparseLower x := by
  by_contra h
  obtain ⟨C,E,F,a,q,p,n,s,ht,he⟩ := witnesses h
  obtain ⟨y,hy,hlim⟩ := slope_limit hx ht he
  obtain ⟨L,hL⟩ := small_step C E
  obtain ⟨k,hk,hstep⟩ := hL (fun i => (box F s L i).card)
    (Finset.card_pos.mpr box_nonempty) card_box
  let A := box F s L k
  let B := box F s L (k+1)
  let _ : Nonempty A := Finset.nonempty_coe_sort.mpr box_nonempty
  let _ : Nonempty B := Finset.nonempty_coe_sort.mpr box_nonempty
  let f : A → B := fun i => ⟨i.val, box_subset i.property⟩
  have hf : Function.Injective f := fun _ _ hi => Subtype.ext (congrArg (fun v : B => v.val) hi)
  have hAB : Fintype.card A ≤ Fintype.card B := Fintype.card_le_of_injective f hf
  have hs : C * (Fintype.card B - Fintype.card A) + 1 ≤ Fintype.card A := by
    rw [Fintype.card_coe, Fintype.card_coe]
    exact hstep
  obtain ⟨R, hR⟩ := matrix_shift (F := F) (s := s) hk a
  let K := E*L*C + 1 + (C+C+1)
  have hCK : C ≤ K := by unfold K; omega
  have hPK : C+C+1 ≤ K := by unfold K; omega
  have hUK : E*L*C+1 ≤ K := by unfold K; omega
  obtain ⟨U,hU,hl⟩ := hst A B f hf R K
  have hb := box_bound (L := L) (k := k+1) (C := C) (s := s) ht
    (he.mono fun _ e => e.2.2.2.1)
  have hp := numerator_bound ht hlim he
  let P (w : (B → ℚ) × (B → ℚ)) (m : ℕ) :=
    ∑ j : B, (2:ℝ)^(j.val.out m) *
      ((w.1 j:ℝ) * ((q m:ℝ) * 2^(n m)) + (w.2 j:ℝ) * (p m:ℝ)) = 0
  have hrel : ∀ᶠ m in F, ∃ w ∈ (U : Set _), P w m := by
    filter_upwards [he,hR,hb,hp,(eventually_ge_atTop 1).filter_mono ht] with m e hmat hu hnum hm
    obtain ⟨hq,hq',hn,_,hsmall⟩ := e
    refine hl m (q m) (p m) (n m) (fun j => j.val.out m) (correction a s m)
      hm hq (hq'.trans ?_) (hnum.trans ?_) (hn.trans (Nat.mul_le_mul_right m hCK))
      (fun j => (hu j).trans (Nat.mul_le_mul_right m hUK)) hmat ?_
    · exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right m hCK)
    · exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right m hPK)
    · exact power_budget hq' (abs_nonneg _) hsmall.le hAB hs
  obtain ⟨w,hw,hpersist⟩ := (Ultrafilter.eventually_exists_mem_iff
    (f := F) (P := P) U.finite_toSet).mp hrel
  apply leading_scale w (hU w hw) hy hlim
  filter_upwards [hpersist,he] with m hm e
  have hq : 1 ≤ q m := e.1
  have hq0 : (q m:ℝ) ≠ 0 := by exact_mod_cast (show q m ≠ 0 by omega)
  unfold P at hm
  rw [← zero_div ((q m:ℝ) * 2^(n m)), ← hm, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  unfold ratio
  field_simp

#print axioms sparseLower_of_binaryST
end BinaryRank
