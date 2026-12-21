module

public import JetUniform
public import JetMap

@[expose] public section

open Polynomial
open scoped PowerSeries

namespace Thin

variable {F K : Type*} [Field F] [NormedField K]

private theorem jet_polynomial_coeff_bound (p : K[X]) :
    ∃ M ≥ 0, ∀ i, ‖p.coeff i‖ ≤ M := by
  refine ⟨∑ j ∈ Finset.range (p.natDegree+1), ‖p.coeff j‖,
    Finset.sum_nonneg (fun _ _ => norm_nonneg _), fun i => ?_⟩
  by_cases hi : i ≤ p.natDegree
  · exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
  · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hi), norm_zero]
    exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem jet_transfer_uniform_mapped
    (reverse : Bool) (ι : ℝ →+* K) (hι : ∀ r : ℝ, ‖ι r‖ = |r|)
    (f : F →+* K) (q : F) (a b c d : F[X]) (w : F⟦X⟧) {κ R : ℝ} {D : ℕ}
    (hκ : 0 < κ) (hR : 0 ≤ R) (hD : 0 < D)
    (hq : ‖f q‖ = Real.exp (2*κ))
    (hdet : X^D ∣ a*d-b*c) (hb0 : b.coeff 0 = 0) (hd0 : d.coeff 0 ≠ 0)
    (hcoef : ∀ i, ‖f (PowerSeries.coeff i w)‖ ≤ R^i*jetQuadraticWeight (Real.exp κ) D i)
    (hw : (c : F⟦X⟧)+(d : F⟦X⟧)*w -
      ((a : F⟦X⟧)+(b : F⟦X⟧)*w)*PowerSeries.rescale q w = 0) :
    ∃ S B C : ℝ, 2 ≤ S ∧ 0 ≤ B ∧ 0 ≤ C ∧ ∀ s ≥ S, ∀ x : K,
      ‖x‖ ≤ Real.exp (-κ*s) →
      let n := jetStop s S
      let v (p : F[X]) (i : ℕ) := p.eval₂ f (jetPoint (f q) x i)
      ‖jetIterate (fun i => jetDirectionalAction reverse (v a i) (v b i) (v c i) (v d i))
        0 n (jetDirection reverse (jetAt (PowerSeries.map f w) D s (f q) x 0))‖ ≤
          B*Real.exp (-(κ*D)*s^2/4+C*s) := by
  let a' := a.map f
  let b' := b.map f
  let c' := c.map f
  let d' := d.map f
  let L := max (max a'.natDegree b'.natDegree) (max c'.natDegree d'.natDegree)
  have ha : a'.natDegree ≤ L := (le_max_left ..).trans (le_max_left ..)
  have hb : b'.natDegree ≤ L := (le_max_right ..).trans (le_max_left ..)
  have hc : c'.natDegree ≤ L := (le_max_left ..).trans (le_max_right ..)
  have hd : d'.natDegree ≤ L := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨Ma,hMa,hA⟩ := jet_polynomial_coeff_bound a'
  obtain ⟨Mb,hMb,hB⟩ := jet_polynomial_coeff_bound b'
  obtain ⟨Mc,hMc,hC⟩ := jet_polynomial_coeff_bound c'
  obtain ⟨Md,hMd,hD'⟩ := jet_polynomial_coeff_bound d'
  obtain ⟨P,hP,hP'⟩ := jet_polynomial_coeff_bound (a'*d'-b'*c')
  let M := max (max Ma Mb) (max Mc Md)
  have hma : Ma ≤ M := (le_max_left ..).trans (le_max_left ..)
  have hmb : Mb ≤ M := (le_max_right ..).trans (le_max_left ..)
  have hmc : Mc ≤ M := (le_max_left ..).trans (le_max_right ..)
  have hmd : Md ≤ M := (le_max_right ..).trans (le_max_right ..)
  have hdet' : X^D ∣ a'*d'-b'*c' := by
    obtain ⟨p,hp⟩ := hdet
    refine ⟨p.map f, ?_⟩
    simpa only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, a',b',c',d'] using
      congrArg (fun p : F[X] => p.map f) hp
  have hb0' : b'.coeff 0 = 0 := by simp [b', Polynomial.coeff_map, hb0]
  have hd0' : d'.coeff 0 ≠ 0 := by simpa only [d', Polynomial.coeff_map, _root_.map_ne_zero] using hd0
  have hw' : (c' : K⟦X⟧)+(d' : K⟦X⟧)*(PowerSeries.map f w) -
      ((a' : K⟦X⟧)+(b' : K⟦X⟧)*(PowerSeries.map f w))*
        PowerSeries.rescale (f q) (PowerSeries.map f w) = 0 := by
    simpa only [map_zero, map_sub, map_add, map_mul, jet_map_polynomial,
      ← PowerSeries.rescale_map, a',b',c',d'] using congrArg (PowerSeries.map f) hw
  simpa only [Polynomial.eval_map, a', b', c', d'] using
    jet_transfer_uniform reverse ι hι (PowerSeries.map f w) hκ hR (hMa.trans hma) hP hD
      hq hdet' hb0' hd0' ha hb hc hd le_rfl
      (fun i => (hA i).trans hma) (fun i => (hB i).trans hmb)
      (fun i => (hC i).trans hmc) (fun i => (hD' i).trans hmd) hP'
      (fun i => by simpa only [PowerSeries.coeff_map] using hcoef i) hw'

end Thin
