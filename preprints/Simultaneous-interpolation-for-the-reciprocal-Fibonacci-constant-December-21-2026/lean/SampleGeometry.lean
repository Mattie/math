module

public import PrimaryAverage
public import MassGeometry

@[expose] public section

noncomputable section
namespace FibonacciSample
open Filter Finset Topology FibonacciPrimary FibonacciMass
open FibonacciSpacing.Numeric

def orientation (r : Row) : ℤ := if r.mode.positive then 1 else -1

theorem cast_orientation (r : Row) : (orientation r : ℝ) = (r.mode.sign:ℝ) := by
  cases hm : r.mode.positive <;> norm_num [orientation, Mode.sign, hm]

def crossing (r : Row) (d : ℕ) : ℝ := (r.center:ℝ)*d

def remainder (r : Row) (m d : ℕ) : ℤ :=
  orientation r * ((r.mode.slope:ℤ)*(m:ℤ)-(r.layer:ℤ)*(d:ℤ))

def depth (r : Row) (m d : ℕ) : ℕ :=
  ⌊((remainder r m d : ℝ)/(r.mode.slope:ℝ))/2⌋₊+2

def otherEnd (r : Row) (m d : ℕ) : ℤ :=
  (m:ℤ)-orientation r*(2*(depth r m d:ℤ))

theorem cast_center (r : Row) :
    (r.center:ℝ) = (r.layer:ℝ)/(r.mode.slope:ℝ) := by
  unfold Label.center
  push_cast
  rfl

theorem slope_pos (r : Row) : 0 < (r.mode.slope:ℝ) := by
  cases r.mode <;> norm_num [Mode.slope]

theorem signed_distance (r : Row) (m d : ℕ) :
    (remainder r m d : ℝ)/(r.mode.slope:ℝ) =
      (r.mode.sign:ℝ)*((m:ℝ)-crossing r d) := by
  unfold remainder crossing
  push_cast
  rw [cast_orientation, cast_center]
  field_simp [(slope_pos r).ne']

theorem center_interval {r : Row} (hr : r.Valid) {n m d : ℕ} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hn : 0 < n) (ht : sample q = (m:ℝ)/(n:ℝ))
    (hd : d ∈ rowRanks r n q) :
    0 < (remainder r m d : ℝ)/(r.mode.slope:ℝ) ∧
    (remainder r m d : ℝ)/(r.mode.slope:ℝ) < r.widthAt q*(n:ℝ) := by
  have hc : (0:ℝ) < (r.center:ℝ) := by exact_mod_cast r.center_pos hr
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨hla,hhia,_⟩ := mem_innerRanks (rowEndpoints hr hq0 hq1).1 hd
  have hsgn : (r.mode.sign:ℝ) = 1 ∨ (r.mode.sign:ℝ) = -1 := by
    cases hm : r.mode.positive <;> simp [Mode.sign,hm]
  have hw := (r.widthAt_bounds hr hq0 hq1).1
  have ht' : (n:ℝ)*(sample q) = m := by rw [ht, mul_comm, div_mul_cancel₀ _ hp.ne']
  rw [signed_distance]
  rcases hsgn with hs | hs
  · have hh : (sample q - (1:ℝ)*r.widthAt q)/(r.center:ℝ) ≤ sample q/(r.center:ℝ) :=
      (div_le_div_iff_of_pos_right hc).mpr (by linarith)
    unfold Row.loAt at hla
    unfold Row.hiAt at hhia
    rw [hs,min_eq_right hh,← mul_div_assoc] at hla
    rw [hs,max_eq_left hh,← mul_div_assoc,ht'] at hhia
    have hlo := (div_lt_iff₀ hc).mp hla
    have hhi := (lt_div_iff₀ hc).mp hhia
    rw [hs,one_mul]
    unfold crossing
    rw [mul_sub,ht'] at hlo
    constructor <;> nlinarith
  · have hh : sample q/(r.center:ℝ) ≤ (sample q-(-1:ℝ)*r.widthAt q)/(r.center:ℝ) :=
      (div_le_div_iff_of_pos_right hc).mpr (by linarith)
    unfold Row.loAt at hla
    unfold Row.hiAt at hhia
    rw [hs,min_eq_left hh,← mul_div_assoc,ht'] at hla
    rw [hs,max_eq_right hh,← mul_div_assoc] at hhia
    have hlo := (div_lt_iff₀ hc).mp hla
    have hhi := (lt_div_iff₀ hc).mp hhia
    rw [hs,neg_one_mul]
    unfold crossing
    rw [mul_sub,ht'] at hhi
    constructor <;> nlinarith

theorem otherEnd_bounds {r : Row} {m d : ℕ}
    (hr : 0 ≤ (remainder r m d : ℝ)/(r.mode.slope:ℝ)) :
    2 < (r.mode.sign:ℝ)*(crossing r d-(otherEnd r m d:ℝ)) ∧
    (r.mode.sign:ℝ)*(crossing r d-(otherEnd r m d:ℝ)) ≤ 4 := by
  let s := (remainder r m d : ℝ)/(r.mode.slope:ℝ)
  have ht := Nat.lt_floor_add_one (s/2)
  have hb := Nat.floor_le (div_nonneg hr (show (0:ℝ) ≤ 2 by norm_num))
  have hh : (depth r m d:ℝ) = (⌊s/2⌋₊:ℝ)+2 := by
    unfold depth s
    push_cast
    rfl
  have ho : (otherEnd r m d:ℝ) = m-(r.mode.sign:ℝ)*(2*(depth r m d:ℝ)) := by
    unfold otherEnd
    push_cast
    rw [cast_orientation]
  have hs : (r.mode.sign:ℝ)^2=1 := by
    cases hm : r.mode.positive <;> norm_num [Mode.sign,hm]
  have hdiff : (r.mode.sign:ℝ)*(crossing r d-(otherEnd r m d:ℝ)) =
      2*(depth r m d:ℝ)-s := by
    unfold s
    rw [ho,signed_distance]
    linear_combination 2*(depth r m d:ℝ)*hs
  rw [hdiff,hh]
  constructor <;> linarith

theorem sample_grid {n : ℕ} (hn : 0 < n) (j : ℕ) :
    sample (gridPoint n j) = (2*(gridStart n+j:ℕ):ℝ)/(n:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [gridPoint_formula hn]
  unfold sample
  have hgap : (g:ℝ)-(f:ℝ) ≠ 0 := gap_pos.ne'
  unfold gap
  push_cast
  field_simp [hgap,hn'.ne']
  ring

end FibonacciSample
