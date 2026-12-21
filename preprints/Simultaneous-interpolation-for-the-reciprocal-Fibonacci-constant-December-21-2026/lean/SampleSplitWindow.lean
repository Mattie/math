module

public import SampleWindow

@[expose] public section

noncomputable section
namespace FibonacciSample
open Filter Finset Topology FibonacciMass FibonacciPrimary
open FibonacciSpacing.Numeric

/-- The earlier of the two positive crossings is on the slope-six grid for
even periods, and on the slope-eight grid for odd periods. -/
def splitK6 (l : ℕ) : ℕ := if l % 2 = 0 then 6*l+2 else 6*l+4
def splitK8 (l : ℕ) : ℕ := if l % 2 = 0 then 8*l+3 else 8*l+5
def splitK7 (l : ℕ) : ℕ := if l % 2 = 0 then 7*l+3 else 7*l+5

def splitCenter6 (l : ℕ) : ℚ := if l % 2 = 0 then l+1/3 else l+2/3
def splitCenter8 (l : ℕ) : ℚ := if l % 2 = 0 then l+3/8 else l+5/8

/-- From the later crossing up to the next slope-seven grid point. -/
def splitV (l : ℕ) : ℚ := if l % 2 = 0 then l+3/8 else l+2/3
def splitW (l : ℕ) : ℚ := if l % 2 = 0 then l+3/7 else l+5/7

theorem splitV_lower (l : ℕ) : (l:ℝ)+3/8 ≤ (splitV l:ℝ) := by
  by_cases he : l % 2 = 0 <;> norm_num [splitV,he]

theorem splitW_bounds (l : ℕ) : 0 < (splitW l:ℝ) ∧ (splitW l:ℝ) < (l:ℝ)+1 := by
  by_cases he : l % 2 = 0 <;> norm_num [splitW,he] <;> positivity

def splitLowAtEnd (l : ℕ) (t : ℚ) : ℚ :=
  max ((t-a)/splitCenter8 l) (max ((t-i)/splitCenter6 l) (t/splitW l))

def splitEligible (l : ℕ) : Prop :=
  splitLowAtEnd l f < f/splitV l ∧ splitLowAtEnd l g < g/splitV l

instance (l : ℕ) : Decidable (splitEligible l) := by unfold splitEligible; infer_instance

def splitLayers : Finset ℕ := (range 512).filter splitEligible

def splitLow (l : ℕ) (q : ℝ) : ℝ :=
  (1-q)*(splitLowAtEnd l f:ℝ)+q*(splitLowAtEnd l g:ℝ)

def splitHigh (l : ℕ) (q : ℝ) : ℝ := sample q/(splitV l:ℝ)

def splitRanks (l n : ℕ) (q : ℝ) : Finset ℕ :=
  innerRanks (fun _ => True) n (splitLow l q) (splitHigh l q)

private theorem interpolate_mono {q u v U V : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hu : u ≤ U) (hv : v ≤ V) : (1-q)*u+q*v ≤ (1-q)*U+q*V :=
  add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hq'))
    (mul_le_mul_of_nonneg_left hv hq)

theorem split_atEnd_bounds (l : ℕ) (t : ℚ) :
    (t-a)/splitCenter8 l ≤ splitLowAtEnd l t ∧
    (t-i)/splitCenter6 l ≤ splitLowAtEnd l t ∧
    t/splitW l ≤ splitLowAtEnd l t := by
  unfold splitLowAtEnd
  exact ⟨le_max_left ..,(le_max_left ..).trans (le_max_right ..),
    (le_max_right ..).trans (le_max_right ..)⟩

theorem split_low_bounds (l : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    (sample q-(a:ℝ))/(splitCenter8 l:ℝ) ≤ splitLow l q ∧
    (sample q-(i:ℝ))/(splitCenter6 l:ℝ) ≤ splitLow l q ∧
    sample q/(splitW l:ℝ) ≤ splitLow l q := by
  have hF := split_atEnd_bounds l f
  have hG := split_atEnd_bounds l g
  have p₁ : ((f:ℝ)-(a:ℝ))/(splitCenter8 l:ℝ) ≤ (splitLowAtEnd l f:ℝ) := by exact_mod_cast hF.1
  have p₂ : ((g:ℝ)-(a:ℝ))/(splitCenter8 l:ℝ) ≤ (splitLowAtEnd l g:ℝ) := by exact_mod_cast hG.1
  have p₃ : ((f:ℝ)-(i:ℝ))/(splitCenter6 l:ℝ) ≤ (splitLowAtEnd l f:ℝ) := by exact_mod_cast hF.2.1
  have p₄ : ((g:ℝ)-(i:ℝ))/(splitCenter6 l:ℝ) ≤ (splitLowAtEnd l g:ℝ) := by exact_mod_cast hG.2.1
  have p₅ : (f:ℝ)/(splitW l:ℝ) ≤ (splitLowAtEnd l f:ℝ) := by exact_mod_cast hF.2.2
  have p₆ : (g:ℝ)/(splitW l:ℝ) ≤ (splitLowAtEnd l g:ℝ) := by exact_mod_cast hG.2.2
  refine ⟨?_,?_,?_⟩
  · convert interpolate_mono hq hq' p₁ p₂ using 1
    all_goals simp only [sample,splitLow]
    ring
  · convert interpolate_mono hq hq' p₃ p₄ using 1
    all_goals simp only [sample,splitLow]
    ring
  · convert interpolate_mono hq hq' p₅ p₆ using 1
    all_goals simp only [sample,splitLow]
    ring

theorem split_high_linear (l : ℕ) (q : ℝ) : splitHigh l q =
    (1-q)*((f:ℝ)/(splitV l:ℝ))+q*((g:ℝ)/(splitV l:ℝ)) := by
  unfold splitHigh sample
  ring

theorem split_endpoints {l : ℕ} (hl : l ∈ splitLayers) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    0 ≤ splitLow l q ∧ splitLow l q ≤ splitHigh l q ∧ splitHigh l q ≤ 3 := by
  have hL : splitEligible l := (mem_filter.mp hl).2
  have hF : (splitLowAtEnd l f:ℝ) ≤ (f:ℝ)/(splitV l:ℝ) := by exact_mod_cast hL.1.le
  have hG : (splitLowAtEnd l g:ℝ) ≤ (g:ℝ)/(splitV l:ℝ) := by exact_mod_cast hL.2.le
  have hw : 0 < (splitW l:ℝ) := (splitW_bounds l).1
  have hv : (3/8:ℝ) ≤ (splitV l:ℝ) := by
    linarith [splitV_lower l, Nat.cast_nonneg (α:=ℝ) l]
  have hg : (g:ℝ) ≤ 3*(3/8:ℝ) := by norm_num [g,FibonacciSpacing.Numeric.r]
  have hf : (f:ℝ) ≤ g := by norm_num [f,g,FibonacciSpacing.Numeric.l,FibonacciSpacing.Numeric.r]
  refine ⟨(div_nonneg (sample_pos hq hq').le hw.le).trans (split_low_bounds l hq hq').2.2,?_,?_⟩
  · rw [split_high_linear]
    exact interpolate_mono hq hq' hF hG
  · unfold splitHigh
    apply (div_le_iff₀ (by linarith : (0:ℝ) < (splitV l:ℝ))).mpr
    have hx : sample q ≤ g := by unfold sample; nlinarith [mul_nonneg (sub_nonneg.mpr hq') (sub_nonneg.mpr hf)]
    linarith

theorem split_rank_ratio {l n d : ℕ} (hl : l ∈ splitLayers) {q : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hd : d ∈ splitRanks l n q) :
    0 < d ∧ (splitV l:ℝ) < sample q*(n:ℝ)/(d:ℝ) ∧
      sample q*(n:ℝ)/(d:ℝ) < (splitW l:ℝ) := by
  obtain ⟨hlo,hhi,_⟩ := mem_innerRanks (split_endpoints hl hq hq').1 hd
  have hdd : 0 < (d:ℝ) := (mul_nonneg (Nat.cast_nonneg _) (split_endpoints hl hq hq').1).trans_lt hlo
  have hv : 0 < (splitV l:ℝ) := by linarith [splitV_lower l, Nat.cast_nonneg (α:=ℝ) l]
  have hw : 0 < (splitW l:ℝ) := (splitW_bounds l).1
  have hh := mul_le_mul_of_nonneg_left (split_low_bounds l hq hq').2.2
    (Nat.cast_nonneg (α:=ℝ) n)
  refine ⟨by exact_mod_cast hdd,(lt_div_iff₀ hdd).mpr ?_,(div_lt_iff₀ hdd).mpr ?_⟩
  · unfold splitHigh at hhi
    rw [← mul_div_assoc] at hhi
    have h := (lt_div_iff₀ hv).mp hhi
    linarith [show (d:ℝ)*(splitV l:ℝ) = (splitV l:ℝ)*(d:ℝ) by ring,
      show (n:ℝ)*sample q = sample q*n by ring]
  · rw [← mul_div_assoc] at hh
    have h := (div_lt_iff₀ hw).mp (hh.trans_lt hlo)
    linarith [show (d:ℝ)*(splitW l:ℝ) = (splitW l:ℝ)*(d:ℝ) by ring,
      show (n:ℝ)*sample q = sample q*n by ring]

theorem split_rank_disjoint {l k n : ℕ} (hl : l ∈ splitLayers) (hk : k ∈ splitLayers)
    (hlk : l ≠ k) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    Disjoint (splitRanks l n q) (splitRanks k n q) := by
  rw [Finset.disjoint_left]
  intro d hL hK
  have h₁ := (split_rank_ratio hl hq hq' hL).2
  have h₂ := (split_rank_ratio hk hq hq' hK).2
  rcases lt_or_gt_of_ne hlk with h | h
  · have hN : (l:ℝ)+1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [hN,h₁.2,h₂.1,(splitW_bounds l).2,splitV_lower k]
  · have hN : (k:ℝ)+1 ≤ l := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [hN,h₁.1,h₂.2,(splitW_bounds k).2,splitV_lower l]

end FibonacciSample
