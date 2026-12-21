module

public import SampleSplitCredit
public import SampleSplitMass
public import SampleSplitDisjoint

@[expose] public section

noncomputable section
namespace FibonacciSample
open Filter Topology Finset Polynomial FibFrame FibonacciMass FibonacciPrimary
open FibFrame.Gates
open FibonacciSpacing.Numeric
set_option maxRecDepth 1400
set_option maxHeartbeats 1000000

theorem split_eventually_divides :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℝ, 0 ≤ q → q ≤ 1 → ∀ d ∈ splitRankSet n q,
      ∀ m : ℕ, ∀ hm : Even m, sample q = (m:ℝ)/(n:ℝ) →
      ∀ A : O[X] × O[X], (∀ b ∈ cells n, gateCondition A b) → ∀ u v : ℤ,
        (primaryPower d:O) ∣
          A.1.eval (pointO m)*(Z m hm.two_dvd u v).1 +
            A.2.eval (pointO m)*(Z m hm.two_dvd u v).2 := by
  obtain ⟨D,hD⟩ := eventually_atTop.mp (eventually_no_small_prime 7200)
  filter_upwards [eventually_ge_atTop (1024*(max 401 D)),eventually_gt_atTop (0:ℕ)]
    with n hn hn₀ q hq hq' d hd m hm ht A hA u v
  obtain ⟨l,hl,hRank⟩ := mem_biUnion.mp hd
  obtain ⟨hp,_,hW⟩ := split_rank_ratio hl hq hq' hRank
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn₀.ne'
  have hsample : sample q*(n:ℝ) = m := by rw [ht,div_mul_cancel₀ _ hn']
  have hD' : (0:ℝ) < d := by exact_mod_cast hp
  rw [hsample] at hW
  have hl' : (l:ℝ) ≤ 511 := by
    exact_mod_cast (show l ≤ 511 by have := mem_range.mp (mem_filter.mp hl).1; omega)
  have hMW : (m:ℝ) < 512*(d:ℝ) := by
    have hh := (div_lt_iff₀ hD').mp hW
    have hw : (splitW l:ℝ) < 512 := by linarith [(splitW_bounds l).2]
    exact hh.trans (mul_lt_mul_of_pos_right hw hD')
  have hMF : (n:ℝ)/2 ≤ m := by
    have hf : (1/2:ℝ) ≤ f := by norm_num [f,FibonacciSpacing.Numeric.l]
    have hg : (1/2:ℝ) ≤ g := by norm_num [g,FibonacciSpacing.Numeric.r]
    have hh : (1/2:ℝ) ≤ sample q := by
      unfold sample
      nlinarith [mul_nonneg (sub_nonneg.mpr hq') (sub_nonneg.mpr hf),
        mul_nonneg hq (sub_nonneg.mpr hg)]
    have hmul := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) n)
    rw [hsample] at hmul
    linarith
  have hDn : 1024*(max 401 D:ℕ) ≤ n := hn
  have hDn' : (1024:ℝ)*(max 401 D:ℕ) ≤ n := by exact_mod_cast hDn
  have hDD : max 401 D ≤ d := by
    exact_mod_cast (show ((max 401 D:ℕ):ℝ) ≤ d by linarith)
  have hmd : m < 512*d := by exact_mod_cast hMW
  obtain ⟨hV,hW,h6,h8⟩ := split_rank_bounds hl hq hq' hn₀ hRank ht
  apply primaryPower_order_dvd hp
  intro p hp'
  exact split_rank_sample_dvd (l:=l) hm ((le_max_left _ _).trans hDD) hp'
    (hD _ ((le_max_right _ _).trans hDD) _ hp') (by decide) (by omega) hV hW h6 h8 A hA u v

theorem split_factor_coprime_old (hrs : ∀ r ∈ rows, r.Valid)
    {n : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    (productAt rows n q).Coprime (splitSampleFactor n q) := by
  unfold productAt
  apply Nat.coprime_list_prod_left_iff.mpr
  intro k hk
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hk
  have hValid := hrs r hr
  unfold splitSampleFactor primaryProduct
  refine Nat.coprime_prod_left_iff.mpr fun u hu =>
    Nat.coprime_prod_right_iff.mpr fun v hv => ?_
  obtain ⟨l,hl,hv⟩ := mem_biUnion.mp hv
  exact primaryPower_coprime (rowRanks_pos hValid hq hq' hu)
    (split_rank_ratio hl hq hq' hv).1
    (by rintro rfl; exact Finset.disjoint_left.mp (split_old_disjoint hValid hl hq hq') hv hu)

theorem verified_combined_order_sample_dvd (hrs : ∀ r ∈ rows, r.Valid)
    (hOld : ∀ᶠ n : ℕ in atTop, ∀ j < gridCount n, ∀ u v : ℤ, ∀ A : O[X] × O[X],
      (∀ b ∈ cells n, gateCondition A b) →
      (productAt rows n (gridPoint n j):O) ∣
        A.1.eval (pointO (2*(gridStart n+j)))*(orderZ (gridStart n+j) u v).1 +
          A.2.eval (pointO (2*(gridStart n+j)))*(orderZ (gridStart n+j) u v).2) :
    ∀ᶠ n : ℕ in atTop, ∀ j < gridCount n, ∀ u v : ℤ, ∀ A : O[X] × O[X],
      (∀ b ∈ cells n, gateCondition A b) →
      (combinedSampleFactor n (gridPoint n j):O) ∣
        A.1.eval (pointO (2*(gridStart n+j)))*(orderZ (gridStart n+j) u v).1 +
          A.2.eval (pointO (2*(gridStart n+j)))*(orderZ (gridStart n+j) u v).2 := by
  filter_upwards [split_eventually_divides,hOld,eventually_gt_atTop (0:ℕ)]
    with n hSplit hOld hn j hj u v A hA
  obtain ⟨hq,hq'⟩ := gridPoint_unit hn hj
  have hs : sample (gridPoint n j) = ((2*(gridStart n+j):ℕ):ℝ)/(n:ℝ) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using sample_grid hn j
  unfold combinedSampleFactor
  rw [Nat.cast_mul]
  apply (coprime_nat_order (split_factor_coprime_old hrs hq hq')).mul_dvd (hOld j hj u v A hA)
  apply primaryProduct_order_dvd
  intro d hd
  obtain ⟨l,hl,hRank⟩ := mem_biUnion.mp hd
  exact ⟨(split_rank_ratio hl hq hq' hRank).1,
    hSplit _ hq hq' d hd _ (even_two.mul_right _) hs A hA u v⟩

end FibonacciSample
