module

public import LevelRamps

@[expose] public section

noncomputable section
namespace FibFrame.Gates

theorem cubic_tangent_ge {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) :
    a^3+3*a^2*(x-a) ≤ x^3 := by
  nlinarith only [mul_nonneg (sq_nonneg (x-a)) (show 0 ≤ x+2*a by linarith)]

theorem clipped_cubic_tangent_ge (x : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    a^3+3*a^2*(x-a) ≤ ramp x ^ 3 := by
  have h := cubic_tangent_ge (ramp_nonneg x) ha
  have ht := mul_le_mul_of_nonneg_left (le_ramp x) (by positivity : 0 ≤ 3*a^2)
  linarith only [h,ht]

theorem entire_form_two_cuts {x y : ℝ} (hx : x ≤ 1) (hy : 0 ≤ y) (hyx : y ≤ x) :
    (1:ℝ)/3471 ≤
      x^3/2334+(x-y)^3/2694+
        2*((0.277+y/2)^3-(0.277:ℝ)^3)/(3*224.5)+
      max (ramp (1-x)^3/1028) (ramp (1-0.277-y)^3/1028) := by
  let x₀ : ℝ := 0.455672
  let y₀ : ℝ := x₀-0.277
  let a : ℝ := 1-x₀
  let g : ℝ := 3*x₀^2/2334+3*(x₀-y₀)^2/2694
  let b : ℝ := 3*a^2/1028
  let w : ℝ := g/b
  let d : ℝ := -3*(x₀-y₀)^2/2694+(0.277+y₀/2)^2/224.5
  let F : ℝ := x₀^3/2334+(x₀-y₀)^3/2694+
    2*((0.277+y₀/2)^3-(0.277:ℝ)^3)/(3*224.5)+a^3/1028
  have hw₀ : 0 ≤ w := by norm_num [w,g,b,a,y₀,x₀]
  have hw₁ : w ≤ 1 := by norm_num [w,g,b,a,y₀,x₀]
  have hb : b ≠ 0 := by norm_num [b,a,x₀]
  have hwb : w*b = g := by unfold w; field_simp
  have ha : 0 ≤ a := by norm_num [a,x₀]
  have hxx := cubic_tangent_ge (hy.trans hyx) (by norm_num [x₀] : 0 ≤ x₀)
  have hxy := cubic_tangent_ge (sub_nonneg.mpr hyx) (by norm_num [y₀,x₀] : 0 ≤ x₀-y₀)
  have htt := cubic_tangent_ge (show 0 ≤ (0.277:ℝ)+y/2 by positivity)
    (by norm_num [y₀,x₀] : 0 ≤ (0.277:ℝ)+y₀/2)
  have hg : F-a^3/1028+g*(x-x₀)+d*(y-y₀) ≤
      x^3/2334+(x-y)^3/2694+
      2*((0.277+y/2)^3-(0.277:ℝ)^3)/(3*224.5) := by
    unfold F g d
    norm_num at hxx hxy htt ⊢
    linarith only [hxx,hxy,htt]
  have h1 := clipped_cubic_tangent_ge (1-x) ha
  have h2 := clipped_cubic_tangent_ge (1-0.277-y) ha
  let u := ramp (1-x)^3/1028
  let v := ramp (1-0.277-y)^3/1028
  have hU : a^3/1028-b*(x-x₀) ≤ u := by
    calc
      _ = (a^3+3*a^2*((1-x)-a))/1028 := by unfold b a; ring
      _ ≤ _ := div_le_div_of_nonneg_right h1 (by norm_num)
  have hV : a^3/1028-b*(y-y₀) ≤ v := by
    calc
      _ = (a^3+3*a^2*((1-0.277-y)-a))/1028 := by unfold b a y₀; ring
      _ ≤ _ := div_le_div_of_nonneg_right h2 (by norm_num)
  have hm : w*u+(1-w)*v ≤ max u v := by
    have h₁ := mul_le_mul_of_nonneg_left (le_max_left u v) hw₀
    have h₂ := mul_le_mul_of_nonneg_left (le_max_right u v) (sub_nonneg.mpr hw₁)
    linarith only [h₁,h₂]
  have hp : a^3/1028-g*(x-x₀)-(b-g)*(y-y₀) ≤ max u v := by
    refine le_trans ?_ hm
    have h₁ := mul_le_mul_of_nonneg_left hU hw₀
    have h₂ := mul_le_mul_of_nonneg_left hV (sub_nonneg.mpr hw₁)
    have h3 : (1-w)*b = b-g := by linarith only [hwb]
    calc
      _ = w*(a^3/1028-b*(x-x₀))+(1-w)*(a^3/1028-b*(y-y₀)) := by
        calc
          _ = a^3/1028-(w*b)*(x-x₀)-((1-w)*b)*(y-y₀) := by rw [hwb,h3]
          _ = _ := by ring
      _ ≤ _ := add_le_add h₁ h₂
  have hY : |y-y₀| ≤ 1 := by
    apply abs_le.mpr
    norm_num [y₀,x₀]
    constructor <;> linarith
  have hrem : -|g+d-b| ≤ (g+d-b)*(y-y₀) := by
    have hAbs := mul_le_mul_of_nonneg_left hY (abs_nonneg (g+d-b))
    rw [← abs_mul,mul_one] at hAbs
    exact (neg_le_neg hAbs).trans (neg_abs_le _)
  have hnum : (1:ℝ)/3471 ≤ F-|g+d-b| := by norm_num [F,g,d,b,a,y₀,x₀]
  change _ ≤ _+max u v
  have hh := add_le_add hg hp
  have he : (F-a^3/1028+g*(x-x₀)+d*(y-y₀))+
      (a^3/1028-g*(x-x₀)-(b-g)*(y-y₀)) = F+(g+d-b)*(y-y₀) := by ring
  rw [he] at hh
  exact hnum.trans ((add_le_add_right hrem F).trans hh)

end FibFrame.Gates
