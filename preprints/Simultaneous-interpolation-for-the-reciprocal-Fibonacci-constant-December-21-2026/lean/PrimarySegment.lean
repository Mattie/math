module

public import PrimaryLoss
public import PrimaryInterval

@[expose] public section

noncomputable section
namespace FibonacciPrimary
open Finset Filter Topology MeasureScout MeasureScout.Density

def innerRanks (P : ℕ → Prop) [DecidablePred P] (n : ℕ) (L U : ℝ) : Finset ℕ :=
  (Ioc ⌊(n:ℝ)*L⌋₊ (⌊(n:ℝ)*U⌋₊-1)).filter P

def primaryProduct (ranks : Finset ℕ) : ℕ := ∏ d ∈ ranks, primaryPower d

theorem primaryPower_pos (d : ℕ) : 0 < primaryPower d := by
  apply prod_pos
  intro p hp
  exact Nat.pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos

theorem primaryProduct_log (s : Finset ℕ) :
    lg (primaryProduct s) = ∑ d ∈ s, primaryAtom d := by
  unfold primaryProduct lg
  push_cast
  rw [Real.log_prod, sum_div]
  · exact sum_congr rfl fun d _ => (primaryAtom_eq_log d).symm
  · intro d hd
    exact_mod_cast (primaryPower_pos d).ne'

theorem mem_innerRanks {P : ℕ → Prop} [DecidablePred P] {n : ℕ} {L U : ℝ}
    (hL : 0 ≤ L) {d : ℕ} (hd : d ∈ innerRanks P n L U) :
    (n:ℝ)*L < d ∧ (d:ℝ) < (n:ℝ)*U ∧ P d := by
  obtain ⟨⟨hlo,hhi⟩,hp⟩ := mem_filter.mp hd |>.imp_left mem_Ioc.mp
  have hx : 0 ≤ (n:ℝ)*L := mul_nonneg (Nat.cast_nonneg _) hL
  have ho : (n:ℝ)*L < (d:ℝ) := (Nat.floor_lt hx).mp hlo
  have ht : d < ⌊(n:ℝ)*U⌋₊ := by omega
  exact ⟨ho, Nat.lt_of_lt_floor ht, hp⟩

theorem innerRanks_gap {P : ℕ → Prop} [DecidablePred P] {n : ℕ} {L U : ℝ} (_hL : 0 ≤ L) :
    primaryPrefix P (⌊(n:ℝ)*U⌋₊-1) - primaryPrefix P ⌊(n:ℝ)*L⌋₊ ≤
      lg (primaryProduct (innerRanks P n L U)) := by
  rw [primaryProduct_log]
  unfold primaryPrefix innerRanks
  let a := ⌊(n:ℝ)*L⌋₊
  let b := ⌊(n:ℝ)*U⌋₊-1
  change (∑ d ∈ (Ioc 0 b).filter P, primaryAtom d) -
    (∑ d ∈ (Ioc 0 a).filter P, primaryAtom d) ≤ ∑ d ∈ (Ioc a b).filter P, primaryAtom d
  by_cases h : a ≤ b
  · have hsubset : (Ioc 0 a).filter P ⊆ (Ioc 0 b).filter P := by
      intro d hd
      simp only [mem_filter, mem_Ioc] at *
      exact ⟨⟨hd.1.1, hd.1.2.trans h⟩,hd.2⟩
    clear hsubset
    simp_rw [sum_filter]
    linarith [sum_Ioc_consecutive (fun d => if P d then primaryAtom d else 0) (Nat.zero_le a) h]
  · have hsubset : (Ioc 0 b).filter P ⊆ (Ioc 0 a).filter P := by
      intro d hd
      simp only [mem_filter, mem_Ioc] at *
      exact ⟨⟨hd.1.1, hd.1.2.trans (not_le.mp h).le⟩,hd.2⟩
    have hb := sum_le_sum_of_subset_of_nonneg (f:=primaryAtom) hsubset
      (fun d _ _ => sum_nonneg fun p _ => weight_nonneg d p)
    have hn : 0 ≤ ∑ d ∈ (Ioc a b).filter P, primaryAtom d :=
      sum_nonneg (fun d _ => sum_nonneg (fun p _ => weight_nonneg d p))
    linarith

theorem uniform_inner_lower {P : ℕ → Prop} [DecidablePred P] {a : ℝ}
    (ha : asymp (primaryPrefix P) a) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ L U : ℝ, 0 ≤ L → L ≤ U → U ≤ C →
      a*(U^2-L^2)-ε ≤ lg (primaryProduct (innerRanks P n L U))/(n:ℝ)^2 := by
  have hd : Tendsto (fun n : ℕ => (|a| * (2*C))*(1/(n:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (|a| * (2*C))
  filter_upwards [prefix_uniform ha hC (show 0 < ε/3 by positivity),
    hd.eventually (gt_mem_nhds (show 0 < ε/3 by positivity)),
    eventually_gt_atTop (0:ℕ)] with n he hn hnpos L U hL hLU hU
  change (|a| * (2*C))*(1/(n:ℝ)) < ε/3 at hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hnpos
  let U' := max 0 (U-1/(n:ℝ))
  have hU' : 0 ≤ U' := le_max_left _ _
  have hU'U : U' ≤ U :=
    max_le (hL.trans hLU) (sub_le_self _ (div_nonneg (by norm_num) hp.le))
  have hwidth : U-U' ≤ 1/(n:ℝ) := by
    have hh : U-1/(n:ℝ) ≤ U' := le_max_right _ _
    linarith
  have hf : ⌊(n:ℝ)*U'⌋₊ = ⌊(n:ℝ)*U⌋₊-1 := by
    unfold U'
    rw [mul_max_of_nonneg _ _ hp.le, mul_zero, mul_sub, mul_one_div,
      div_self hp.ne', ← Nat.floor_sub_one]
    by_cases h : (n:ℝ)*U-1 ≤ 0
    · rw [max_eq_left h, Nat.floor_zero, Nat.floor_eq_zero.mpr (by linarith)]
    · rw [max_eq_right (not_le.mp h).le]
  have he1 := he L hL (hLU.trans hU)
  have he2 := he U' hU' (hU'U.trans hU)
  rw [hf] at he2
  have hsq : U^2-U'^2 ≤ (2*C)*(1/(n:ℝ)) := by
    have h := mul_le_mul hwidth (show U+U' ≤ 2*C by linarith) (by linarith) (by positivity)
    nlinarith
  have hdiff : a*U^2-a*U'^2 ≤ ε/3 := by
    rw [← mul_sub]
    have hnon : 0 ≤ U^2-U'^2 := sub_nonneg.mpr (pow_le_pow_left₀ hU' hU'U 2)
    calc
      _ ≤ |a| * (U^2-U'^2) := mul_le_mul_of_nonneg_right (le_abs_self _) hnon
      _ ≤ _ := ((mul_le_mul_of_nonneg_left hsq (abs_nonneg a)).trans
        (by rw [← mul_assoc]; exact hn.le))
  have hgap := div_le_div_of_nonneg_right
    (innerRanks_gap (P:=P) (n:=n) (U:=U) hL) (sq_nonneg (n:ℝ))
  rw [sub_div] at hgap
  have h1 := (abs_lt.mp he1).2
  have h2 := (abs_lt.mp he2).1
  nlinarith

end FibonacciPrimary
