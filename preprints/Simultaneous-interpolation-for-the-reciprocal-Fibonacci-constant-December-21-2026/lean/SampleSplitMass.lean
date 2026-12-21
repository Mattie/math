module

public import SampleSplitWindow
public import PrimaryAverage

@[expose] public section

noncomputable section
namespace FibonacciSample
open Filter Finset Topology FibonacciMass FibonacciPrimary MeasureScout
open FibonacciSpacing.Numeric
set_option maxRecDepth 1000

def splitRankSet (n : ℕ) (q : ℝ) : Finset ℕ :=
  splitLayers.biUnion fun l => splitRanks l n q

def splitSampleFactor (n : ℕ) (q : ℝ) : ℕ := primaryProduct (splitRankSet n q)

def combinedSampleFactor (n : ℕ) (q : ℝ) : ℕ := productAt rows n q * splitSampleFactor n q

theorem splitSampleFactor_pos (n : ℕ) (q : ℝ) : 0 < splitSampleFactor n q := by
  unfold splitSampleFactor primaryProduct
  exact prod_pos fun d _ => primaryPower_pos d

theorem combinedSampleFactor_pos (n : ℕ) (q : ℝ) : 0 < combinedSampleFactor n q :=
  Nat.mul_pos (productAt_pos _ _ _) (splitSampleFactor_pos _ _)

def splitLayerDensity (l : ℕ) (q : ℝ) : ℝ := (rho:ℝ)*(splitHigh l q^2-splitLow l q^2)

def splitDensity (q : ℝ) : ℝ := ∑ l ∈ splitLayers, splitLayerDensity l q

theorem splitDensity_quadratic : Quadratic splitDensity := by
  let lf (l : ℕ) : ℝ := (splitLowAtEnd l f:ℝ)
  let lg (l : ℕ) : ℝ := (splitLowAtEnd l g:ℝ)
  let uf (l : ℕ) : ℝ := ((f:ℝ)/(splitV l:ℝ))
  let ug (l : ℕ) : ℝ := ((g:ℝ)/(splitV l:ℝ))
  refine ⟨∑ l ∈ splitLayers, (rho:ℝ)*(uf l^2-lf l^2),
    ∑ l ∈ splitLayers, 2*(rho:ℝ)*(uf l*(ug l-uf l)-lf l*(lg l-lf l)),
    ∑ l ∈ splitLayers, (rho:ℝ)*((ug l-uf l)^2-(lg l-lf l)^2),?_⟩
  intro q
  unfold splitDensity
  rw [Finset.sum_mul,Finset.sum_mul,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro l hl
  rw [splitLayerDensity,split_high_linear]
  change (rho:ℝ) * (((1-q)*uf l+q*ug l)^2-((1-q)*lf l+q*lg l)^2) = _
  ring

theorem splitSampleFactor_log {n : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    lg (splitSampleFactor n q) = ∑ l ∈ splitLayers, lg (primaryProduct (splitRanks l n q)) := by
  unfold splitSampleFactor
  simp_rw [primaryProduct_log]
  exact Finset.sum_biUnion fun l hl k hk hne => split_rank_disjoint hl hk hne hq hq'

theorem split_density_lower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      splitDensity q-ε ≤ lg (splitSampleFactor n q)/(n:ℝ)^2 := by
  let δ := ε/(splitLayers.card+1:ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [uniform_inner_lower primary_all_asymp (show (0:ℝ) ≤ 3 by norm_num) hδ]
    with n hN q hq hq'
  rw [splitSampleFactor_log hq hq',Finset.sum_div]
  have hi (l : ℕ) (hl : l ∈ splitLayers) :
      splitLayerDensity l q-δ ≤ lg (primaryProduct (splitRanks l n q))/(n:ℝ)^2 := by
    obtain ⟨hL,hLU,hU⟩ := split_endpoints hl hq hq'
    have hSQ : 0 ≤ splitHigh l q^2-splitLow l q^2 := sub_nonneg.mpr
      (pow_le_pow_left₀ hL hLU _)
    have hC : (rho:ℝ) ≤ Density.c := rho_le
    exact (sub_le_sub_right (mul_le_mul_of_nonneg_right hC hSQ) _).trans (hN _ _ hL hLU hU)
  have hS := sum_le_sum hi
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hS
  have hδb : (splitLayers.card:ℝ)*δ ≤ ε := by
    unfold δ
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  unfold splitDensity
  linarith

def splitCellMass (l : ℕ) : ℚ :=
  let uf := f/splitV l
  let ug := g/splitV l
  let lf := splitLowAtEnd l f
  let lg := splitLowAtEnd l g
  rho*((uf^2+uf*ug+ug^2)-(lf^2+lf*lg+lg^2))/3

def splitScale : ℚ := 10^30
def splitIntegerCredit (l : ℕ) : ℤ := (splitScale*splitCellMass l).floor
def splitMass : ℚ := (∑ l ∈ splitLayers, splitIntegerCredit l : ℤ)/(splitScale:ℚ)

def splitCreditAt (l : ℕ) : ℤ := if splitEligible l then splitIntegerCredit l else 0

theorem splitMass_credit : splitMass = (∑ l ∈ range 512, splitCreditAt l : ℤ)/splitScale := by
  simp only [splitMass,splitLayers,sum_filter,splitCreditAt]

theorem split_mass_le_mean : (splitMass:ℝ) ≤
    (splitDensity 0+4*splitDensity (1/2)+splitDensity 1)/6 := by
  have hs : (0:ℝ) < splitScale := by norm_num [splitScale]
  have hC (l : ℕ) : ((splitIntegerCredit l:ℤ):ℝ)/(splitScale:ℝ) ≤ (splitCellMass l:ℝ) := by
    apply (div_le_iff₀ hs).mpr
    have hf := Rat.floor_le (splitScale*splitCellMass l)
    exact_mod_cast (show (splitIntegerCredit l:ℚ) ≤ splitCellMass l*splitScale by
      simpa [splitIntegerCredit,mul_comm] using hf)
  have hm (l : ℕ) : (splitCellMass l:ℝ) =
      (splitLayerDensity l 0+4*splitLayerDensity l (1/2)+splitLayerDensity l 1)/6 := by
    simp only [splitCellMass,splitLayerDensity,split_high_linear,splitLow]
    push_cast
    ring
  unfold splitMass splitDensity
  push_cast
  rw [Finset.sum_div,Finset.mul_sum,← sum_add_distrib,← sum_add_distrib,Finset.sum_div]
  exact sum_le_sum fun l _ => (hC l).trans_eq (hm l)

theorem split_average_lower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (M:ℝ)*(splitMass:ℝ)-ε ≤
      gridMean (fun q => lg (splitSampleFactor n q)/(n:ℝ)^2) n := by
  have hm : gap/2 = (M:ℝ) := by norm_num [gap,M,f,g,l,r]
  have hmi : (M:ℝ) < 1 := by norm_num [M,l,r]
  have hm0 : 0 ≤ (M:ℝ) := by norm_num [M,l,r]
  have hb := mul_le_mul_of_nonneg_left split_mass_le_mean hm0
  have hlim := gridMean_quadratic splitDensity_quadratic
  rw [hm] at hlim
  have hgrid := gridCount_lim
  rw [hm] at hgrid
  have hmean := hlim.eventually (lt_mem_nhds (show
      (M:ℝ)*(splitMass:ℝ)-ε/2 <
      (M:ℝ)*((splitDensity 0+4*splitDensity (1/2)+splitDensity 1)/6) by linarith))
  have hcnt := hgrid.eventually (gt_mem_nhds hmi)
  filter_upwards [hmean,hcnt,split_density_lower (show 0 < ε/2 by positivity),
    eventually_gt_atTop (0:ℕ)] with n hmn hcnt hs hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hc : gridMean splitDensity n - (ε/2)*((gridCount n:ℝ)/(n:ℝ)) ≤
      gridMean (fun q => lg (splitSampleFactor n q)/(n:ℝ)^2) n := by
    unfold gridMean
    rw [← mul_div_assoc,← sub_div,← nsmul_eq_mul']
    have h : (∑ j ∈ range (gridCount n), splitDensity (gridPoint n j)) -
          gridCount n • (ε/2) =
        ∑ j ∈ range (gridCount n), (splitDensity (gridPoint n j)-ε/2) := by
      rw [sum_sub_distrib,sum_const,card_range]
    rw [h]
    apply div_le_div_of_nonneg_right _ hn'.le
    exact sum_le_sum fun j hj =>
      let hh := gridPoint_unit hn (mem_range.mp hj)
      hs _ hh.1 hh.2
  have hh : (ε/2)*((gridCount n:ℝ)/(n:ℝ)) ≤ ε/2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hcnt.le (show 0 ≤ ε/2 by positivity)
  linarith

def combinedSampleMass (n : ℕ) : ℝ :=
  gridMean (fun q => lg (combinedSampleFactor n q)/(n:ℝ)^2) n

theorem combined_average_lower {B ε : ℝ}
    (hOld : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (M:ℝ)*(mass:ℝ)-δ ≤ normalizedSampleMass n)
    (hB : B ≤ (mass:ℝ)+(splitMass:ℝ)) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (M:ℝ)*B-ε ≤ combinedSampleMass n := by
  have hm : 0 ≤ (M:ℝ) := by norm_num [M,l,r]
  have hB' := mul_le_mul_of_nonneg_left hB hm
  filter_upwards [hOld (show 0 < ε/2 by positivity),
    split_average_lower (show 0 < ε/2 by positivity)] with n hA hS
  have he : combinedSampleMass n = normalizedSampleMass n +
      gridMean (fun q => lg (splitSampleFactor n q)/(n:ℝ)^2) n := by
    unfold combinedSampleMass normalizedSampleMass gridMean combinedSampleFactor
    rw [← add_div,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro j hj
    simp only
    rw [← add_div]
    unfold lg
    push_cast
    rw [Real.log_mul (by exact_mod_cast (productAt_pos rows n (gridPoint n j)).ne')
      (by exact_mod_cast (splitSampleFactor_pos n (gridPoint n j)).ne'),add_div]
  rw [he]
  nlinarith

end FibonacciSample
