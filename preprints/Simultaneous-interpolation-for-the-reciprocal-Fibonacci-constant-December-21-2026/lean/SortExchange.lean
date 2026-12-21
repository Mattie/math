module

public import Spacing
public import PrimaryGrid
public import Mathlib.Data.Fintype.Perm

@[expose] public section

noncomputable section
namespace FibonacciSort
open Finset

theorem swap_sum_difference {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → β) (F : ι → β → ℝ) {i j : ι} (hij : i ≠ j) :
    (∑ k, F k (u (Equiv.swap i j k))) - (∑ k, F k (u k)) =
      F i (u j) + F j (u i) - (F i (u i) + F j (u j)) := by
  have hi : i ∈ (univ : Finset ι) := mem_univ _
  have hj : j ∈ ((univ : Finset ι).erase i) := mem_erase.mpr ⟨Ne.symm hij,mem_univ _⟩
  have H (w : ι → ℝ) : (∑ k, w k) =
      (∑ k ∈ ((univ : Finset ι).erase i).erase j, w k) + w j + w i := by
    rw [sum_erase_add _ w hj,sum_erase_add _ w hi]
  rw [H (fun k => F k (u (Equiv.swap i j k))),H (fun k => F k (u k))]
  have hSum : (∑ k ∈ ((univ : Finset ι).erase i).erase j, F k (u (Equiv.swap i j k))) =
      ∑ k ∈ ((univ : Finset ι).erase i).erase j, F k (u k) := by
    apply sum_congr rfl
    intro k hk
    obtain ⟨hkj,hki⟩ := mem_erase.mp hk
    rw [Equiv.swap_apply_of_ne_of_ne (mem_erase.mp hki).1 hkj]
  rw [hSum,Equiv.swap_apply_left,Equiv.swap_apply_right]
  ring

theorem exists_pair_optimal_perm {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → β) (F : ι → β → ℝ) :
    ∃ σ : Equiv.Perm ι, (∑ i, F i (u i)) ≤ (∑ i, F i (u (σ i))) ∧
      ∀ i j : ι, F i (u (σ j)) + F j (u (σ i)) ≤ F i (u (σ i)) + F j (u (σ j)) := by
  classical
  let S (σ : Equiv.Perm ι) := ∑ i, F i (u (σ i))
  obtain ⟨σ,_,hσ⟩ := exists_max_image (univ : Finset (Equiv.Perm ι)) S
    ⟨Equiv.refl _,mem_univ _⟩
  refine ⟨σ,hσ (Equiv.refl _) (mem_univ _),?_⟩
  intro i j
  by_cases hij : i = j
  · simp [hij]
  have hh := hσ ((Equiv.swap i j).trans σ) (mem_univ _)
  have he := swap_sum_difference (u ∘ σ) F hij
  change (∑ k, F k (u (σ (Equiv.swap i j k)))) ≤ (∑ k, F k (u (σ k))) at hh
  exact sub_nonpos.mp (he ▸ sub_nonpos.mpr hh)

theorem le_depth_of_antitone {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {cap : ℕ} {T : ι → Bool} {a : ι → ℕ}
    (hCap : Fintype.card ι ≤ cap)
    (hDistinct : ∀ i j, T i = T j → a i < cap → a i = a j → i = j)
    (hAnti : ∀ i j, i < j → T i = T j → a j ≤ a i) (i : ι) :
    ((univ : Finset ι).filter fun j => i < j ∧ T j = T i).card ≤ a i := by
  classical
  let S := (univ : Finset ι).filter fun j => i < j ∧ T j = T i
  change S.card ≤ a i
  by_cases hi : a i < cap
  · rw [← card_range (a i)]
    apply card_le_card_of_injOn a
    · intro j hj
      obtain ⟨_,hj,hT⟩ := mem_filter.mp hj
      have hj' := hAnti i j hj hT.symm
      have hne : a j ≠ a i := fun he => hj.ne' (hDistinct j i hT (lt_of_le_of_lt hj' hi) he)
      exact mem_range.mpr (lt_of_le_of_ne hj' hne)
    · intro j hj k hk he
      obtain ⟨_,hj,hjT⟩ := mem_filter.mp hj
      obtain ⟨_,_,hkT⟩ := mem_filter.mp hk
      exact hDistinct j k (hjT.trans hkT.symm) (lt_of_le_of_lt (hAnti i j hj hjT.symm) hi) he
  · exact (card_le_univ S).trans (hCap.trans (Nat.le_of_not_gt hi))

def sampleScore (H E j : ℝ) (t : ℝ) (b : Bool) (a : ℝ) : ℝ :=
  (if b then H*t^2-(H+E+j) else -E*t^2-j*t)-a*t

theorem sorted_sample_data {N cap : ℕ} {t : Fin N → ℝ} (ht : StrictMono t)
    {f H E j δ : ℝ} (hf : 0 ≤ f) (htf : ∀ i, f ≤ t i)
    (hHE : 0 ≤ H+E) (hδ : 0 ≤ δ) (hscale : 0 < δ)
    (hCut : (cap:ℝ)*δ < 2*f*(H+E)+j) (hCap : N ≤ cap)
    (Q : Fin N → Bool) (d : Fin N → ℕ) (hd : ∀ i, d i ≤ cap)
    (hUnique : ∀ i k, Q i = Q k → d i < cap → d i = d k → i = k) :
    ∃ σ : Equiv.Perm (Fin N), Monotone (Q ∘ σ) ∧
      (∑ i, sampleScore H E j (t i) (Q i) ((d i:ℝ)*δ)) ≤
        (∑ i, sampleScore H E j (t i) (Q (σ i))
          (((univ.filter fun k => i < k ∧ Q (σ k) = Q (σ i)).card:ℝ)*δ)) := by
  classical
  obtain ⟨σ,hσ,hmax⟩ := exists_pair_optimal_perm (fun i => (Q i,d i))
    (fun i z => sampleScore H E j (t i) z.1 ((z.2:ℝ)*δ))
  have hQ : Monotone (Q ∘ σ) := by
    intro i k hik
    rcases hik.eq_or_lt with rfl|hik
    · rfl
    cases hi : Q (σ i) <;> cases hk : Q (σ k) <;> simp [Function.comp_apply,hi,hk]
    have hD : ((d (σ i):ℝ)*δ)-((d (σ k):ℝ)*δ) < 2*f*(H+E)+j := by
      have h1 : ((d (σ i):ℝ)*δ) ≤ (cap:ℝ)*δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hd (σ i)) hδ
      have h2 : 0 ≤ (d (σ k):ℝ)*δ := mul_nonneg (Nat.cast_nonneg _) hδ
      linarith
    have he := FibonacciSpacing.exchange (htf i) (ht hik) hHE hD
    have hh := hmax i k
    simp only [sampleScore,hi,hk,Bool.false_eq_true,ite_false,ite_true] at hh
    unfold FibonacciSpacing.advantage at he
    linarith
  have hD (i k : Fin N) (hik : i < k) (hT : Q (σ i) = Q (σ k)) : d (σ k) ≤ d (σ i) := by
    by_contra! hh
    have h1 := mul_pos (sub_pos.mpr (ht hik))
      (mul_pos (sub_pos.mpr (show (d (σ i):ℝ) < d (σ k) by exact_mod_cast hh)) hscale)
    have H := hmax i k
    simp only [sampleScore,hT] at H
    nlinarith
  have hRank := le_depth_of_antitone (ι:=Fin N) (T:=Q ∘ σ) (a:=d ∘ σ)
    (by simpa using hCap)
    (fun i k h₁ h₂ h₃ => σ.injective (hUnique (σ i) (σ k) h₁ h₂ h₃))
    hD
  refine ⟨σ,hQ,hσ.trans (sum_le_sum fun i _ => ?_)⟩
  apply sub_le_sub_left
  have hR : ((univ.filter fun k => i < k ∧ Q (σ k) = Q (σ i)).card:ℝ) ≤ (d (σ i):ℝ) := by
    exact_mod_cast hRank i
  have hx := mul_le_mul_of_nonneg_right hR hδ
  exact mul_le_mul_of_nonneg_right hx (hf.trans (htf i))

end FibonacciSort
