module

public import LevelOverlapCount
public import Mathlib.Data.Finset.Sort

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Finset

theorem strictMono_fin_le_nat {K : ℕ} {F : Fin K → ℕ} (hF : StrictMono F) (i : Fin K) :
    (i:ℕ) ≤ F i := by
  cases K with
  | zero => exact Fin.elim0 i
  | succ K =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      exact Nat.succ_le_of_lt (ih.trans_lt (hF (Fin.castSucc_lt_succ (i:=i))))

theorem sum_monotone_prefix (S : Finset ℕ) {F : ℕ → ℝ} (hF : Monotone F) :
    (∑ i ∈ range S.card,F i) ≤ ∑ i ∈ S,F i := by
  let f := S.orderEmbOfFin rfl
  calc
    _ = ∑ i : Fin S.card,F (i:ℕ) := (Fin.sum_univ_eq_sum_range F _).symm
    _ ≤ ∑ i : Fin S.card,F (f i) :=
      sum_le_sum fun i _ => hF (strictMono_fin_le_nat f.strictMono i)
    _ = _ := by
      change (∑ i : Fin S.card,F (f.toEmbedding i)) = _
      rw [←sum_map]
      exact congrArg (fun T : Finset ℕ => ∑ i ∈ T,F i) (S.map_orderEmbOfFin_univ rfl)

def padeWeight (y : ℕ) : ℝ :=
  389*((y/578:ℕ):ℝ)*(((y/578:ℕ):ℝ)-1)

theorem padeWeight_nonneg (y : ℕ) : 0 ≤ padeWeight y := by
  unfold padeWeight
  by_cases h : y/578=0
  · simp [h]
  · have h' : (1:ℝ) ≤ (y/578:ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    positivity

theorem padeWeight_mono : Monotone padeWeight := by
  intro x y hxy
  have h : x/578 ≤ y/578 := Nat.div_le_div_right hxy
  by_cases hx : x/578=0
  · simpa [padeWeight,hx] using padeWeight_nonneg y
  · have hx' : (1:ℝ) ≤ (x/578:ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hx
    have h' : ((x/578:ℕ):ℝ) ≤ ((y/578:ℕ):ℝ) := by exact_mod_cast h
    have hDiff := mul_nonneg (sub_nonneg.mpr h')
      (show 0 ≤ ((x/578:ℕ):ℝ)+((y/578:ℕ):ℝ)-1 by linarith)
    unfold padeWeight
    nlinarith

theorem padeWeight_lower (y : ℕ) :
    (389/(578:ℝ)^2)*(y:ℝ)^2-3*(y:ℝ) ≤ padeWeight y := by
  let q := ((y/578:ℕ):ℝ)
  let u := (y:ℝ)/578
  have hq : 0 ≤ q := Nat.cast_nonneg _
  have hqu : q ≤ u := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 578)).mpr
    unfold q
    exact_mod_cast (show y/578*578 ≤ y from Nat.div_mul_le_self _ _)
  have huq : u ≤ q+1 := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 578)).mpr
    unfold q
    exact_mod_cast (show y ≤ (y/578+1)*578 by omega)
  have h₁ := mul_le_mul_of_nonneg_right (show u-q ≤ 1 by linarith)
    (show 0 ≤ u+q by linarith)
  have h₂ : 389*((u:ℝ)^2-q*(q-1)) ≤ 3*(y:ℝ) := by
    unfold u at *
    nlinarith only [h₁,hqu,hq]
  change _ ≤ 389*q*(q-1)
  unfold u at h₂
  nlinarith only [h₂]

theorem padeWeight_sum_lower (K : ℕ) :
    (389/(3*(578:ℝ)^2))*(K:ℝ)^3-4*(K:ℝ)^2 ≤ ∑ i ∈ range K,padeWeight i := by
  have h1 (k : ℕ) : (∑ i ∈ range k, (i:ℝ)) = (k:ℝ)*((k:ℝ)-1)/2 := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring
  have h2 (k : ℕ) :
      (∑ i ∈ range k, (i:ℝ)^2) = (k:ℝ)*((k:ℝ)-1)*(2*(k:ℝ)-1)/6 := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring
  have hs := sum_le_sum (s:=range K) fun y _ => padeWeight_lower y
  rw [sum_sub_distrib,← mul_sum,← mul_sum,h1,h2] at hs
  nlinarith only [hs,sq_nonneg (K:ℝ),Nat.cast_nonneg (α:=ℝ) K]

theorem tailGain_nonneg (n t j : ℕ) : 0 ≤ tailGain n t j := by
  unfold tailGain
  split
  · exact padeWeight_nonneg _
  · exact le_rfl

theorem tailGain_sum_lower {n : ℕ} (z : Row n ↪ Col n) :
    (389/(3*(578:ℝ)^2))*((convHigh z).card:ℝ)^3-4*(n:ℝ)^2 ≤
      ∑ t : Fin (jetLength n), tailGain n t.val (convExponent z t) := by
  let H := convHigh z
  let S := H.image (fun i : Fin (jetLength n) => (i:ℕ)-tailStart n)
  have hI : Set.InjOn (fun i : Fin (jetLength n) => (i:ℕ)-tailStart n) H := by
    intro i hi k hk he
    have hi' := (mem_filter.mp hi).2.1
    have hk' := (mem_filter.mp hk).2.1
    change (i:ℕ)-tailStart n = (k:ℕ)-tailStart n at he
    exact Fin.ext (by omega)
  have he : (∑ i ∈ H, tailGain n i.val (convExponent z i)) = ∑ y ∈ S,padeWeight y := by
    unfold S
    rw [sum_image hI]
    apply sum_congr rfl
    intro i hi
    have h := (mem_filter.mp hi).2.2
    simp [tailGain,h,padeLevel,padeWeight]
  have hC : S.card = H.card := card_image_of_injOn hI
  have hh := (padeWeight_sum_lower H.card).trans
    ((by rw [← hC]; exact sum_monotone_prefix S padeWeight_mono : _ ≤ ∑ y ∈ S,padeWeight y).trans (le_of_eq he.symm))
  have hm : H.card ≤ n := (card_le_univ H).trans (by simpa using jetLength_le n)
  have hm' := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) H.card) (by exact_mod_cast hm : (H.card:ℝ) ≤ n) 2
  have hB := sum_le_sum_of_subset_of_nonneg (subset_univ H) (fun i _ _ => tailGain_nonneg n i.val (convExponent z i))
  linarith only [hh,hm',hB]

end FibFrame.Gates
