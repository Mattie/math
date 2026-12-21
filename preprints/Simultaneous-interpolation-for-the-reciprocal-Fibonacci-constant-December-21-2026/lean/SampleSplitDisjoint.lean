module

public import SampleSplitWindow

@[expose] public section

noncomputable section
namespace FibonacciSample
open Filter Finset Topology FibonacciMass FibonacciPrimary
open FibonacciSpacing.Numeric

theorem split_center_excludes {r : Row} (hr : r.Valid) (l : ℕ) :
    (r.center:ℝ) < (splitV l:ℝ) ∨ (splitW l:ℝ) < (r.center:ℝ) := by
  by_contra! hb
  rw [cast_center] at hb
  have p := (le_div_iff₀ (slope_pos r)).mp hb.1
  have q := (div_le_iff₀ (slope_pos r)).mp hb.2
  have k := hr.1
  by_cases he : l % 2 = 0
  · norm_num [splitV,splitW,he] at p q
    have p' : (56*l+21)*r.mode.slope ≤ 56*r.layer := by
      exact_mod_cast (show (56*(l:ℝ)+21)*(r.mode.slope:ℝ) ≤ 56*r.layer by nlinarith only [p])
    have q' : 56*r.layer ≤ (56*l+24)*r.mode.slope := by
      exact_mod_cast (show (56:ℝ)*r.layer ≤ (56*(l:ℝ)+24)*(r.mode.slope:ℝ) by nlinarith only [q])
    cases hm : r.mode <;> simp only [hm,Mode.layerOK] at k <;>
      simp only [hm,Mode.slope] at p' q' <;> omega
  · norm_num [splitV,splitW,he] at p q
    have p' : (21*l+14)*r.mode.slope ≤ 21*r.layer := by
      exact_mod_cast (show (21*(l:ℝ)+14)*(r.mode.slope:ℝ) ≤ 21*r.layer by nlinarith only [p])
    have q' : 21*r.layer ≤ (21*l+15)*r.mode.slope := by
      exact_mod_cast (show (21:ℝ)*r.layer ≤ (21*(l:ℝ)+15)*(r.mode.slope:ℝ) by nlinarith only [q])
    cases hm : r.mode <;> simp only [hm,Mode.layerOK] at k <;>
      simp only [hm,Mode.slope] at p' q' <;> omega

private theorem split_grid_gap {r : Row} {k : ℕ} {j : ℤ} {x : ℝ}
    (hk : r.mode.guardedGrid k) (hx : (j:ℝ)/(k:ℝ) = x)
    (hforward : 0 < (r.mode.sign:ℝ)*(x-(r.center:ℝ))) :
    (r.gap:ℝ) ≤ (r.mode.sign:ℝ)*(x-(r.center:ℝ)) := by
  rw [← hx] at hforward ⊢
  exact grid_gap_forward hk hforward

theorem split_old_disjoint {r : Row} (hr : r.Valid) {l n : ℕ} (hl : l ∈ splitLayers)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) : Disjoint (splitRanks l n q) (rowRanks r n q) := by
  rw [Finset.disjoint_left]
  intro d hd hOld
  obtain ⟨hp,hV,hW⟩ := split_rank_ratio hl hq hq' hd
  let t := sample q*(n:ℝ)/(d:ℝ)
  change (splitV l:ℝ) < t at hV
  change t < (splitW l:ℝ) at hW
  obtain ⟨hL,hH,_⟩ := mem_innerRanks (rowEndpoints hr hq hq').1 hOld
  have hD : (0:ℝ) < d := by exact_mod_cast hp
  have hc : (0:ℝ) < r.center := by exact_mod_cast r.center_pos hr
  have hw := (r.widthAt_bounds hr hq hq').1
  have hg := clearance_at hr hq hq'
  have hs := clearance_pos hr
  have hgap : (0:ℝ) < r.gap := by exact_mod_cast r.toLabel.gap_pos
  have hwidth : r.widthAt q*(n:ℝ) < (r.gap:ℝ)*(d:ℝ) := by
    have h₁ := mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α:=ℝ) n)
    have h₂ := mul_lt_mul_of_pos_left hL hgap
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith [mul_nonneg hs.le hn]
  have hopen : 0 < (r.mode.sign:ℝ)*(t-(r.center:ℝ)) ∧
      (r.mode.sign:ℝ)*(t-(r.center:ℝ)) < (r.gap:ℝ) := by
    have ht : t*(d:ℝ) = sample q*n := by unfold t; field_simp
    cases hz : r.mode.positive
    · have hs' : (r.mode.sign:ℝ) = -1 := by simp [Mode.sign,hz]
      have hh : sample q/(r.center:ℝ) ≤ (sample q-(-1:ℝ)*r.widthAt q)/(r.center:ℝ) :=
        (div_le_div_iff_of_pos_right hc).mpr (by linarith)
      unfold Row.loAt at hL
      unfold Row.hiAt at hH
      rw [hs',min_eq_left hh,← mul_div_assoc] at hL
      rw [hs',max_eq_right hh,← mul_div_assoc] at hH
      have h₁ := (div_lt_iff₀ hc).mp hL
      have h₂ := (lt_div_iff₀ hc).mp hH
      rw [hs']
      constructor <;> by_contra! hh' <;>
        have hm := mul_le_mul_of_nonneg_right hh' hD.le <;> nlinarith
    · have hs' : (r.mode.sign:ℝ) = 1 := by simp [Mode.sign,hz]
      have hh : (sample q-(1:ℝ)*r.widthAt q)/(r.center:ℝ) ≤ sample q/(r.center:ℝ) :=
        (div_le_div_iff_of_pos_right hc).mpr (by linarith)
      unfold Row.loAt at hL
      unfold Row.hiAt at hH
      rw [hs',min_eq_right hh,← mul_div_assoc] at hL
      rw [hs',max_eq_left hh,← mul_div_assoc] at hH
      have h₁ := (div_lt_iff₀ hc).mp hL
      have h₂ := (lt_div_iff₀ hc).mp hH
      rw [hs']
      constructor <;> by_contra! hh' <;>
        have hm := mul_le_mul_of_nonneg_right hh' hD.le <;> nlinarith
  rcases split_center_excludes hr l with hcV | hcW
  · have hs' : (r.mode.sign:ℝ) = 1 := by
      cases zz : r.mode.positive <;> simp [Mode.sign,zz] at hopen ⊢
      linarith [hopen.1]
    have hG : (r.gap:ℝ) ≤ (r.mode.sign:ℝ)*((splitV l:ℝ)-(r.center:ℝ)) := by
      have hForward : 0 < (r.mode.sign:ℝ)*((splitV l:ℝ)-(r.center:ℝ)) := by
        simpa [hs'] using sub_pos.mpr hcV
      by_cases he : l % 2 = 0
      · exact split_grid_gap (k:=8) (j:=(splitK8 l:ℤ)) (by simp [Mode.guardedGrid])
          (by norm_num [splitK8,splitV,he]; ring) hForward
      · exact split_grid_gap (k:=6) (j:=(splitK6 l:ℤ)) (by simp [Mode.guardedGrid])
          (by norm_num [splitK6,splitV,he]; ring) hForward
    rw [hs'] at hopen hG
    linarith [hopen.2]
  · have hz : r.mode.positive = false := by
      cases zz : r.mode.positive <;> simp [Mode.sign,zz] at hopen ⊢
      linarith [hopen.1]
    have hs' : (r.mode.sign:ℝ) = -1 := by simp [Mode.sign,hz]
    have hG : (r.gap:ℝ) ≤ (r.mode.sign:ℝ)*((splitW l:ℝ)-(r.center:ℝ)) := by
      have hForward : 0 < (r.mode.sign:ℝ)*((splitW l:ℝ)-(r.center:ℝ)) := by
        rw [hs']
        linarith
      refine split_grid_gap (k:=7) (j:=(splitK7 l:ℤ)) ?_ ?_ hForward
      · refine Or.inr (Or.inl ⟨rfl,?_⟩)
        intro he
        simp [he,Mode.positive] at hz
      · by_cases he : l % 2 = 0 <;> norm_num [splitK7,splitW,he] <;> ring
    rw [hs'] at hopen hG
    linarith [hopen.2]

end FibonacciSample
