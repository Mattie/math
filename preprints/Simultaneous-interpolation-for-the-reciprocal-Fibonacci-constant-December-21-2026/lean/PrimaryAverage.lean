module

public import PrimarySample
public import PrimaryGrid

@[expose] public section

noncomputable section
namespace FibonacciPrimary
open Finset Filter Topology FibonacciMass MeasureScout
open FibonacciSpacing.Numeric

def Quadratic (h : ℝ → ℝ) : Prop := ∃ A B C : ℝ, ∀ q, h q = A+B*q+C*q^2

theorem rowDensity_quadratic (r : Row) : Quadratic (rowDensity r) := by
  let c := (rho:ℝ)/((r.center:ℝ)^2*(r.mode.factor:ℝ))
  let dy := (r.Y:ℝ)-(r.y:ℝ)
  let ds := (g:ℝ)-(f:ℝ)
  let sg := (r.mode.sign:ℝ)
  refine ⟨c*(2*(f:ℝ)*(r.y:ℝ)-sg*(r.y:ℝ)^2),
    c*(2*((f:ℝ)*dy+ds*(r.y:ℝ))-2*sg*(r.y:ℝ)*dy),
    c*(2*ds*dy-sg*dy^2), fun q => ?_⟩
  unfold rowDensity FibonacciSpacing.area sample Row.widthAt c dy ds sg
  ring

theorem densityAt_quadratic (rs : List Row) : Quadratic (densityAt rs) := by
  induction rs with
  | nil => exact ⟨0,0,0,by simp [densityAt]⟩
  | cons r rs ih =>
    obtain ⟨A,B,C,h⟩ := ih
    obtain ⟨a,b,c,hr⟩ := rowDensity_quadratic r
    refine ⟨a+A,b+B,c+C,fun q => ?_⟩
    change rowDensity r q + densityAt rs q = _
    rw [h,hr]
    ring

private theorem sum_cast_range (K : ℕ) :
    (∑ j ∈ range K, (j:ℝ)) = (K:ℝ)*((K:ℝ)-1)/2 := by
  induction K with
  | zero => simp
  | succ K ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring

private theorem sum_sq_range (K : ℕ) :
    (∑ j ∈ range K, (j:ℝ)^2) = (K:ℝ)*((K:ℝ)-1)*(2*(K:ℝ)-1)/6 := by
  induction K with
  | zero => simp
  | succ K ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring

def gridMean (h : ℝ → ℝ) (n : ℕ) : ℝ :=
  (∑ j ∈ range (gridCount n), h (gridPoint n j))/(n:ℝ)

theorem gridMean_quadratic {h : ℝ → ℝ} (hh : Quadratic h) :
    Tendsto (gridMean h) atTop (𝓝 ((gap/2)*((h 0+4*h (1/2)+h 1)/6))) := by
  obtain ⟨A,B,C,he⟩ := hh
  let W (n : ℕ) := gridStep n*(gridCount n:ℝ)
  have hW : Tendsto W atTop (𝓝 1) := gridScale_lim
  have hQ := gridOffset_lim
  have hV := gridStep_lim
  have hK := gridCount_lim
  have h₁ := hW.sub hV
  have h₂ := (hW.const_mul 2).sub hV
  have hB := (hQ.add (h₁.div_const 2)).const_mul B
  have hC := (((hQ.pow 2).add (hQ.mul h₁)).add ((h₁.mul h₂).div_const 6)).const_mul C
  have hl := hK.mul ((tendsto_const_nhds (x:=A)).add hB |>.add hC)
  have hlam : (gap/2) * (A+B*((0:ℝ)+(1-0)/2) +
        C*((0:ℝ)^2+0*(1-0)+(1-0)*(2*1-0)/6)) =
      (gap/2)*((h 0+4*h (1/2)+h 1)/6) := by simp only [he]; ring
  rw [hlam] at hl
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  unfold gridMean
  simp_rw [he, gridPoint]
  let o := gridOffset n
  let d := gridStep n
  let K := gridCount n
  have hsum :
      (∑ j ∈ range K, (A+B*(o+d*(j:ℝ))+C*(o+d*(j:ℝ))^2)) =
      (K:ℝ)*(A+B*(o+(d*(K:ℝ)-d)/2) +
        C*(o^2+o*(d*(K:ℝ)-d)+(d*(K:ℝ)-d)*(2*(d*(K:ℝ))-d)/6)) := by
    have hs (j : ℕ) : A+B*(o+d*(j:ℝ))+C*(o+d*(j:ℝ))^2 =
        (A+B*o+C*o^2)+(B*d+2*C*o*d)*(j:ℝ)+(C*d^2)*(j:ℝ)^2 := by ring
    simp_rw [hs]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const,
      nsmul_eq_mul, card_range, sum_cast_range, sum_sq_range]
    ring
  change _ = (∑ j ∈ range K, (A+B*(o+d*(j:ℝ))+C*(o+d*(j:ℝ))^2))/(n:ℝ)
  rw [hsum]
  change ((K:ℝ)/(n:ℝ))*(A+B*(o+(d*(K:ℝ)-d)/2) +
    C*(o^2+o*(d*(K:ℝ)-d)+(d*(K:ℝ)-d)*(2*(d*(K:ℝ))-d)/6)) = _
  ring

def normalizedSampleMass (n : ℕ) : ℝ :=
  gridMean (fun q => lg (productAt rows n q)/(n:ℝ)^2) n

theorem average_lower (rs : List Row) (hrs : ∀ r ∈ rs, r.Valid) {B ε : ℝ}
    (hB : B ≤ (densityAt rs 0+4*densityAt rs (1/2)+densityAt rs 1)/6) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (M:ℝ)*B-ε ≤
      gridMean (fun q => lg (productAt rs n q)/(n:ℝ)^2) n := by
  have hm : gap/2 = (M:ℝ) := by norm_num [gap,M,f,g,l,r]
  have hmi : (M:ℝ) < 1 := by norm_num [M,l,r]
  have hm0 : 0 ≤ (M:ℝ) := by norm_num [M,l,r]
  have hb := mul_le_mul_of_nonneg_left hB hm0
  have hlim := gridMean_quadratic (densityAt_quadratic rs)
  rw [hm] at hlim
  have hgrid := gridCount_lim
  rw [hm] at hgrid
  have hmean := hlim.eventually (lt_mem_nhds (show
      (M:ℝ)*B-ε/2 <
      (M:ℝ)*((densityAt rs 0+4*densityAt rs (1/2)+densityAt rs 1)/6) by linarith))
  have hcnt := hgrid.eventually (gt_mem_nhds hmi)
  filter_upwards [hmean, hcnt, productAt_lower rs hrs (show 0 < ε/2 by positivity),
    eventually_gt_atTop (0:ℕ)] with n hmn hcnt hs hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hc : gridMean (densityAt rs) n - (ε/2)*((gridCount n:ℝ)/(n:ℝ)) ≤
      gridMean (fun q => lg (productAt rs n q)/(n:ℝ)^2) n := by
    unfold gridMean
    rw [← mul_div_assoc, ← sub_div, ← nsmul_eq_mul']
    have h :
      (∑ j ∈ range (gridCount n), densityAt rs (gridPoint n j)) -
          gridCount n • (ε/2) =
        ∑ j ∈ range (gridCount n), (densityAt rs (gridPoint n j)-ε/2) := by
      rw [sum_sub_distrib, sum_const, card_range]
    rw [h]
    apply div_le_div_of_nonneg_right _ hn'.le
    exact sum_le_sum fun j hj =>
      let hh := gridPoint_unit hn (mem_range.mp hj)
      hs _ hh.1 hh.2
  have hh : (ε/2)*((gridCount n:ℝ)/(n:ℝ)) ≤ ε/2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hcnt.le (show 0 ≤ ε/2 by positivity)
  linarith

theorem verified_average_lower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (M:ℝ)*(mass:ℝ)-ε ≤ normalizedSampleMass n :=
  average_lower rows verified_rows.1 verified_density_mean hε

end FibonacciPrimary
