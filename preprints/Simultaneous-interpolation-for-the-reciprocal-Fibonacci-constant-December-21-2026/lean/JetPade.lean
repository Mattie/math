module

public import JetPadeInduct

@[expose] public section

open Polynomial
open scoped PowerSeries

namespace Thin

variable {F : Type*} [NormedField F]

theorem jet_pade_estimates (q : F) (a b c d : F[X]) (w : F⟦X⟧) (D L : ℕ)
    (hq : ‖q‖ ≤ 1) (hD : X^D ∣ a*d-b*c) (hb0 : b.coeff 0 = 0) (hd0 : d.coeff 0 ≠ 0)
    (ha : a.natDegree ≤ L) (hb : b.natDegree ≤ L) (hc : c.natDegree ≤ L) (hd : d.natDegree ≤ L)
    (hw : (c : F⟦X⟧)+(d : F⟦X⟧)*w =
      ((a : F⟦X⟧)+(b : F⟦X⟧)*w)*PowerSeries.rescale q w)
    (hcoefw : ∃ R > 0, ∀ i, ‖PowerSeries.coeff i w‖ ≤ R^i) :
    ∃ B ≥ 1, ∃ R ≥ 1, ∀ n : ℕ, ∃ Q : F[X], Q.coeff 0 = 1 ∧ Q.natDegree ≤ L*n ∧
      (∀ i, ‖Q.coeff i‖ ≤ B^n*R^i) ∧
      (∀ i > L*n, ‖PowerSeries.coeff i ((Q : F⟦X⟧)*w)‖ ≤
        B^n*R^i*‖q‖^(D*jetTri n)) := by
  obtain ⟨R₀,hR₀,hw₀⟩ := hcoefw
  let R₁ := max 1 R₀
  have hR₁ : 1 ≤ R₁ := le_max_left ..
  have hR₀R₁ : R₀ ≤ R₁ := le_max_right ..
  have hR₁0 : 0 < R₁ := zero_lt_one.trans_le hR₁
  obtain ⟨Ma,hMa,hA⟩ := jet_geometric_polynomial a hR₁0
  obtain ⟨Mb,hMb,hB⟩ := jet_geometric_polynomial b hR₁0
  obtain ⟨Mc,hMc,hC⟩ := jet_geometric_polynomial c hR₁0
  obtain ⟨Md,hMd,hE⟩ := jet_geometric_polynomial d hR₁0
  let M := max (max Ma Mb) (max Mc Md)
  have hMa' : Ma ≤ M := (le_max_left ..).trans (le_max_left ..)
  have hMb' : Mb ≤ M := (le_max_right ..).trans (le_max_left ..)
  have hMc' : Mc ≤ M := (le_max_left ..).trans (le_max_right ..)
  have hMd' : Md ≤ M := (le_max_right ..).trans (le_max_right ..)
  have hM : 0 ≤ M := hMa.trans hMa'
  let R₂ := 2*R₁
  let R := 2*R₂
  have hR₂ : R₁ ≤ R₂ := by dsimp [R₂]; linarith
  have hR : 1 ≤ R := by dsimp [R,R₂]; linarith
  have hp {p : F⟦X⟧} {A : ℝ} (hA : A ≤ M) (hp : ∀ i, ‖PowerSeries.coeff i p‖ ≤ A*R₁^i)
      (i : ℕ) : ‖PowerSeries.coeff i p‖ ≤ M*(R/2)^i := by
    have hr : R/2 = R₂ := by dsimp [R]; ring
    rw [hr]
    exact (hp i).trans (mul_le_mul hA (pow_le_pow_left₀ hR₁0.le hR₂ _) (pow_nonneg hR₁0.le _) hM)
  have hw₂ (i : ℕ) : ‖PowerSeries.coeff i w‖ ≤ (1:ℝ)*R₂^i := by
    rw [one_mul]
    exact (hw₀ i).trans (pow_le_pow_left₀ hR₀.le (hR₀R₁.trans hR₂) i)
  have hw' (i : ℕ) : ‖PowerSeries.coeff i w‖ ≤ R^i := by
    have hR' : R₀ ≤ R := hR₀R₁.trans (by dsimp [R,R₂]; linarith)
    exact (hw₀ i).trans (pow_le_pow_left₀ hR₀.le hR' i)
  let N := ‖(d.coeff 0)⁻¹‖*(Ma+2*Mb)
  have hN : 0 ≤ N := by positivity
  have hfac (i : ℕ) : ‖PowerSeries.coeff i (jetPadeFactor a b d w)‖ ≤ N*(R/2)^i := by
    have hb' (i : ℕ) : ‖PowerSeries.coeff i (b : F⟦X⟧)‖ ≤ Mb*(R₂/2)^i := by
      simpa only [R₂, mul_div_cancel_left₀ R₁ (by norm_num : (2:ℝ) ≠ 0)] using hB i
    have hbw := jet_geometric_product (b : F⟦X⟧) w (show 0 ≤ R₂ by positivity)
      hMb zero_le_one hb' hw₂
    have ha' (i : ℕ) : ‖PowerSeries.coeff i (a : F⟦X⟧)‖ ≤ Ma*R₂^i :=
      (hA i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₁0.le hR₂ i) hMa)
    have H := jet_geometric_plus (a : F⟦X⟧) ((b : F⟦X⟧)*w) ha' hbw
    have hr : R/2 = R₂ := by dsimp [R]; ring
    rw [hr]
    simpa only [jetPadeFactor, N, mul_one] using (jet_geometric_C_mul (d.coeff 0)⁻¹ _ H i)
  let B := max 1 (max (4*M*‖(d.coeff 0)⁻¹‖) (2*N))
  have hB₁ : 1 ≤ B := le_max_left ..
  have hBM : 4*M*‖(d.coeff 0)⁻¹‖ ≤ B := (le_max_left ..).trans (le_max_right ..)
  have hBN : 2*N ≤ B := (le_max_right ..).trans (le_max_right ..)
  refine ⟨B,hB₁,R,hR,fun n => ?_⟩
  let Q := (jetPadePair q a b c d n).1
  let P := (jetPadePair q a b c d n).2
  have hdeg := jetPadePair_degree q a b c d L ha hb hc hd n
  have hgeom := jetPadePair_geom q a b c d (zero_le_one.trans hR) hM hq
    (hp hMa' hA) (hp hMb' hB) (hp hMc' hC) (hp hMd' hE) n
  have herr := jetPadeError_geom q a b c d w (zero_le_one.trans hR) hN hq
    (jetPadeFactor_dvd q a b c d w D hD hb0 hd0 hw) hw hfac hw' n
  refine ⟨Q,jetPadePair_const q a b c d hb0 hd0 n,hdeg.1,fun i => ?_,fun i hi => ?_⟩
  · rw [← Polynomial.coeff_coe]
    exact (hgeom.1 i).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hBM _) (by positivity))
  · have hpz : PowerSeries.coeff i (P : F⟦X⟧) = 0 := by
      rw [Polynomial.coeff_coe]
      exact coeff_eq_zero_of_natDegree_lt (hdeg.2.trans_lt hi)
    have heq : PowerSeries.coeff i (jetPadeError q a b c d w n) =
        PowerSeries.coeff i ((Q : F⟦X⟧)*w) := by
      change PowerSeries.coeff i ((Q : F⟦X⟧)*w-(P : F⟦X⟧)) = _
      rw [map_sub,hpz,sub_zero]
    rw [← heq]
    exact (herr i).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hBN _) (by positivity : 0 ≤ ‖q‖^(D*jetTri n)))
      (by positivity : 0 ≤ R^i)).trans_eq (by ring))

end Thin
