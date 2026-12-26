import BinaryST
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
The class of a varying exponent records that exponent up to a fixed offset on
a set in an ultrafilter. This keeps the eventual matrix coefficients rational.
-/

noncomputable section

namespace BinaryRank

open Filter Topology

variable {F : Ultrafilter ℕ}

def offsets (F : Ultrafilter ℕ) : Setoid (ℕ → ℕ) where
  r u v := ∃ a b : ℕ, ∀ᶠ m in F, u m + a = v m + b
  iseqv := by
    refine ⟨fun _ => ⟨0, 0, Eventually.of_forall fun _ => rfl⟩, ?_, ?_⟩
    · rintro u v ⟨a, b, h⟩
      exact ⟨b, a, h.mono fun _ e => e.symm⟩
    · rintro u v w ⟨a, b, h⟩ ⟨c, d, g⟩
      refine ⟨a + c, b + d, ?_⟩
      filter_upwards [h,g] with m hm gm
      omega

abbrev Scale (F : Ultrafilter ℕ) := Quotient (offsets F)

def level (F : Ultrafilter ℕ) (u : ℕ → ℕ) : Scale F := Quotient.mk (offsets F) u

theorem level_eq (u v : ℕ → ℕ) :
    level F u = level F v ↔ ∃ a b : ℕ, ∀ᶠ m in F, u m + a = v m + b :=
  Quotient.eq

theorem level_out (i : Scale F) : level F i.out = i := i.out_eq

theorem out_offset {v : ℕ → ℕ} {i : Scale F} (h : level F v = i) :
    ∃ a b : ℕ, ∀ᶠ m in F, i.out m + a = v m + b :=
  (level_eq _ _).1 ((level_out i).trans h.symm)

theorem constant_or_unbounded (u : ℕ → ℕ) :
    (∃ c, ∀ᶠ m in F, u m = c) ∨ Tendsto u F atTop := by
  by_cases hc : ∃ c, ∀ᶠ m in F, u m = c
  · exact Or.inl hc
  right
  apply tendsto_atTop.2
  intro b
  by_contra h
  have hh := Ultrafilter.eventually_not.mpr h
  have hf : ∀ᶠ m in F, ∃ c ∈ (Finset.range b : Set ℕ), u m = c :=
    hh.mono fun m hm => ⟨u m, Finset.mem_range.mpr (not_le.mp hm), rfl⟩
  obtain ⟨c, -, hc'⟩ := (Ultrafilter.eventually_exists_mem_iff
    (P := fun c m => u m = c) (Finset.range b).finite_toSet).mp hf
  exact hc ⟨c, hc'⟩

theorem inverse_powers (u : ℕ → ℕ) (hu : Tendsto u F atTop) :
    Tendsto (fun m => ((2:ℝ)^u m)⁻¹) F (𝓝 0) := by
  simpa only [Function.comp_def, inv_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num)).comp hu

theorem smaller_ratio {i j : Scale F} (hne : i ≠ j)
    (h : ∀ᶠ m in F, i.out m ≤ j.out m) :
    Tendsto (fun m => (2:ℝ)^i.out m / 2^j.out m) F (𝓝 0) := by
  rcases constant_or_unbounded (F := F) (fun m => j.out m - i.out m) with ⟨c, hc⟩ | hlim
  · exfalso
    apply hne
    rw [← level_out i, ← level_out j]
    apply (level_eq _ _).mpr
    refine ⟨c, 0, ?_⟩
    filter_upwards [hc,h] with m hm gm
    omega
  · apply (inverse_powers _ hlim).congr'
    filter_upwards [h] with m hm
    rw [pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) hm, ← div_eq_mul_inv, inv_div]

theorem small_step (C E : ℕ) :
    ∃ L : ℕ, ∀ r : ℕ → ℕ, 1 ≤ r 0 → r L ≤ (L+1)^E →
      ∃ k < L, C * (r (k+1) - r k) + 1 ≤ r k := by
  let d : ℝ := (C:ℝ) + 1
  let t := (d+1)/d
  have hd : 0 < d := by unfold d; positivity
  have ht : 1 < t := by unfold t; rw [lt_div_iff₀ hd]; linarith
  have tp : 0 < t := by linarith
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) E ht).bound
    (c := 1 / (2*t)) (by positivity)
  obtain ⟨L, hL⟩ := eventually_atTop.1 h
  have hL' := hL (L+1) (by omega)
  simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ ((L+1:ℕ):ℝ)^E by positivity),
    abs_of_nonneg (show 0 ≤ t^(L+1) by positivity)] at hL'
  have hlt : ((L+1:ℕ):ℝ)^E < t^L := by
    apply lt_of_le_of_lt hL'
    rw [pow_succ]
    field_simp
    linarith
  refine ⟨L, ?_⟩
  intro r hr hrL
  by_contra! hbad
  have aux (k : ℕ) (hk : k ≤ L) : t^k ≤ (r k:ℝ) := by
    induction k with
    | zero => rw [pow_zero]; exact_mod_cast hr
    | succ k ih =>
      have h0 : r k ≤ C * (r (k+1) - r k) := by have := hbad k hk; omega
      have h1 : r k ≤ r (k+1) := by
        by_contra! hc
        rw [Nat.sub_eq_zero_of_le hc.le, Nat.mul_zero] at h0
        omega
      have h2 : (C+1+1) * r k ≤ (C+1) * r (k+1) := by
        rw [Nat.mul_sub] at h0
        have h3 := Nat.mul_le_mul_left C h1
        have h4 : r k + C * r k ≤ C * r (k+1) := by omega
        nlinarith
      rw [pow_succ, mul_comm]
      refine (mul_le_mul_of_nonneg_left (ih (by omega)) tp.le).trans ?_
      unfold t
      rw [div_mul_eq_mul_div, div_le_iff₀ hd, mul_comm (r (k+1):ℝ)]
      unfold d
      exact_mod_cast h2
  have hb : (r L:ℝ) ≤ ((L+1:ℕ):ℝ)^E := by exact_mod_cast hrL
  exact hlt.not_ge ((aux L le_rfl).trans hb)

end BinaryRank
