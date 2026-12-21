module

public import PrimaryTotient
public import PrimaryDyadic

@[expose] public section

noncomputable section
namespace FibonacciPrimary
open Finset Filter Topology MeasureScout.Density
set_option maxHeartbeats 1000000

def T (n : ℕ) : ℝ := ∑ j ∈ Ioc 0 n, (j.totient:ℝ)
def E (n : ℕ) : ℝ := totientPrefix Even n
def R2 (n : ℕ) : ℝ := totientPrefix (fun d => d % 4 = 2) n

theorem T_asymp : asymp T c := by
  have h := normalized_totient_error (fun _ => True)
  have ha : atomPrefix (fun _ => True) = B := by
    funext n
    simp [atomPrefix, B]
  have ht : totientPrefix (fun _ => True) = T := by
    funext n
    simp [totientPrefix, T]
  rw [ha, ht] at h
  have hd := B_asymp.sub h
  rw [sub_zero] at hd
  exact hd.congr' (Eventually.of_forall fun n => by simp [ratio, sub_div])

private theorem even_sum (P : ℕ → Prop) [DecidablePred P] (Q : ℕ → Prop)
    [DecidablePred Q] (n : ℕ) (hP : ∀ j, P (2*j) ↔ Q j)
    (hE : ∀ j, P j → Even j) (w : ℕ → ℝ) :
    (∑ j ∈ (Ioc 0 n).filter P, w j) =
      ∑ j ∈ (Ioc 0 (n/2)).filter Q, w (2*j) := by
  symm
  apply sum_nbij' (fun j => 2*j) (fun j => j/2)
  · intro j hj
    simp only [mem_filter, mem_Ioc] at hj ⊢
    exact ⟨⟨by omega, by omega⟩,(hP j).mpr hj.2⟩
  · intro j hj
    simp only [mem_filter, mem_Ioc] at hj ⊢
    have he := hE j hj.2
    have he' : 2*(j/2)=j := Nat.mul_div_cancel' he.two_dvd
    exact ⟨⟨by omega, by omega⟩,(hP _).mp (by rw [he']; exact hj.2)⟩
  · intro j _
    omega
  · intro j hj
    exact Nat.mul_div_cancel' (hE _ (mem_filter.mp hj).2).two_dvd
  · intro _ _
    rfl

private theorem totient_twice (j : ℕ) :
    ((2*j).totient:ℝ) = j.totient + if Even j then (j.totient:ℝ) else 0 := by
  by_cases hj : Even j
  · rw [Nat.totient_two_mul_of_even hj, ite_eq_left hj]
    push_cast
    ring
  · rw [Nat.totient_two_mul_of_odd (Nat.not_even_iff_odd.mp hj), ite_eq_right hj, add_zero]

theorem E_eq (n : ℕ) : E n = T (n/2) + E (n/2) := by
  unfold E totientPrefix
  rw [even_sum Even (fun _ => True) _ (fun _ => by simp) (fun _ h => h)]
  simp_rw [totient_twice]
  rw [filter_true, sum_add_distrib, ← sum_filter]
  rfl

theorem R2_eq (n : ℕ) : R2 n = T (n/2) - E (n/2) := by
  unfold R2 totientPrefix
  rw [even_sum (fun d => d % 4 = 2) (fun d => ¬ Even d)
    _ (fun j => by rw [Nat.even_iff]; omega)
    (fun j h => by rw [Nat.even_iff]; omega)]
  have hchange : (∑ j ∈ (Ioc 0 (n/2)).filter (fun d => ¬ Even d), ((2*j).totient:ℝ)) =
      ∑ j ∈ (Ioc 0 (n/2)).filter (fun d => ¬ Even d), (j.totient:ℝ) := by
    apply sum_congr rfl
    intro j hj
    rw [Nat.totient_two_mul_of_odd (Nat.not_even_iff_odd.mp (mem_filter.mp hj).2)]
  rw [hchange]
  have h := sum_filter_add_sum_filter_not (s:=Ioc 0 (n/2)) Even (fun j => (j.totient:ℝ))
  unfold T E totientPrefix
  linarith

theorem E_zero : E 0 = 0 := by simp [E,totientPrefix]
theorem T_zero : T 0 = 0 := by simp [T]

theorem E_asymp : asymp E (c/3) := by
  apply dyadic_asymp E_eq _ T_zero T_asymp
  intro n
  unfold E totientPrefix
  refine ⟨sum_nonneg (fun _ _ => Nat.cast_nonneg _), ?_⟩
  calc
    _ ≤ ∑ j ∈ Ioc 0 n, (j.totient:ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ ∑ _ ∈ Ioc 0 n, (n:ℝ) := sum_le_sum (fun j hj => by
      exact_mod_cast j.totient_le.trans (mem_Ioc.mp hj).2)
    _ = _ := by simp [nsmul_eq_mul, sq]

theorem R2_asymp : asymp R2 (c/6) := by
  have h := (asymp_div T_zero T_asymp (by decide : 0 < 2)).sub
    (asymp_div E_zero E_asymp (by decide : 0 < 2))
  norm_num only [Nat.cast_ofNat] at h
  rw [show c*(1/4:ℝ) - (c/3)*(1/4:ℝ) = c/6 by ring] at h
  exact h.congr' (Eventually.of_forall fun n => by simp [ratio, R2_eq, sub_div])

theorem primary_two_mod_four_asymp : asymp (primaryPrefix (fun d => d % 4 = 2)) (c/6) := by
  apply primary_asymp_of_atom
  have h := R2_asymp.add (normalized_totient_error (fun d => d % 4 = 2))
  rw [add_zero] at h
  exact h.congr' (Eventually.of_forall fun n => by simp [ratio, R2, sub_div])

end FibonacciPrimary
