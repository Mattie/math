module

public import JetPadeGeometric

@[expose] public section

open Polynomial
open scoped PowerSeries

namespace Thin

def jetTri : ℕ → ℕ
  | 0 => 0
  | n+1 => jetTri n+n

theorem jetTri_twice (n : ℕ) : 2*jetTri n = n*(n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [jetTri, Nat.succ_sub_one] at *
      rw [Nat.mul_add, ih]
      ring

variable {F : Type*} [NormedField F]

theorem jetPadeError_dvd (q : F) (a b c d : F[X]) (w : F⟦X⟧) (D : ℕ)
    (hfac : PowerSeries.X^D ∣ jetPadeFactor a b d w)
    (hw : (c : F⟦X⟧)+(d : F⟦X⟧)*w =
      ((a : F⟦X⟧)+(b : F⟦X⟧)*w)*PowerSeries.rescale q w) (n : ℕ) :
    PowerSeries.X^(D*n) ∣ jetPadeError q a b c d w n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [jetPadeError_step q a b c d w hw, Nat.mul_succ, pow_add]
    have hp : PowerSeries.X^(D*n) ∣ PowerSeries.rescale q (jetPadeError q a b c d w n) := by
      apply PowerSeries.X_pow_dvd_iff.mpr
      intro i hi
      rw [PowerSeries.coeff_rescale, PowerSeries.X_pow_dvd_iff.mp ih i hi, mul_zero]
    rw [mul_comm (PowerSeries.X^(D*n))]
    exact mul_dvd_mul hfac hp

theorem jetPadeError_geom (q : F) (a b c d : F[X]) (w : F⟦X⟧) {D : ℕ} {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hq : ‖q‖ ≤ 1)
    (hfac : PowerSeries.X^D ∣ jetPadeFactor a b d w)
    (hw : (c : F⟦X⟧)+(d : F⟦X⟧)*w =
      ((a : F⟦X⟧)+(b : F⟦X⟧)*w)*PowerSeries.rescale q w)
    (hcoeff : ∀ i, ‖PowerSeries.coeff i (jetPadeFactor a b d w)‖ ≤ M*(R/2)^i)
    (hcoefw : ∀ i, ‖PowerSeries.coeff i w‖ ≤ R^i) (n i : ℕ) :
    ‖PowerSeries.coeff i (jetPadeError q a b c d w n)‖ ≤
      ((2*M)^n*‖q‖^(D*jetTri n))*R^i := by
  induction n generalizing i with
  | zero => simpa only [pow_zero, jetTri, Nat.mul_zero, one_mul, jetPadeError_zero] using hcoefw i
  | succ n ih =>
    rw [jetPadeError_step q a b c d w hw]
    have hz : ∀ j < D*n, PowerSeries.coeff j (jetPadeError q a b c d w n) = 0 :=
      PowerSeries.X_pow_dvd_iff.mp (jetPadeError_dvd q a b c d w D hfac hw n)
    have hc := jet_geometric_rescale q (jetPadeError q a b c d w n) hR (by positivity) hq ih hz
    refine (jet_geometric_product (jetPadeFactor a b d w)
      (PowerSeries.rescale q (jetPadeError q a b c d w n)) hR hM (by positivity) hcoeff hc i).trans_eq ?_
    rw [jetTri, Nat.mul_add, pow_add, pow_succ (2*M)]
    ring

theorem jetPadePair_geom (q : F) (a b c d : F[X]) {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hq : ‖q‖ ≤ 1)
    (ha : ∀ i, ‖PowerSeries.coeff i (a : F⟦X⟧)‖ ≤ M*(R/2)^i)
    (hb : ∀ i, ‖PowerSeries.coeff i (b : F⟦X⟧)‖ ≤ M*(R/2)^i)
    (hc : ∀ i, ‖PowerSeries.coeff i (c : F⟦X⟧)‖ ≤ M*(R/2)^i)
    (hd : ∀ i, ‖PowerSeries.coeff i (d : F⟦X⟧)‖ ≤ M*(R/2)^i)
    (n : ℕ) :
    let Q := (jetPadePair q a b c d n).1
    let P := (jetPadePair q a b c d n).2
    let B := 4*M*‖(d.coeff 0)⁻¹‖
    (∀ i, ‖PowerSeries.coeff i (Q : F⟦X⟧)‖ ≤ B^n*R^i) ∧
    (∀ i, ‖PowerSeries.coeff i (P : F⟦X⟧)‖ ≤ B^n*R^i) := by
  dsimp only
  let B := 4*M*‖(d.coeff 0)⁻¹‖
  have hB : 0 ≤ B := by positivity
  induction n with
  | zero =>
    simp only [jetPadePair, Polynomial.coe_one, Polynomial.coe_zero, pow_zero, one_mul]
    refine ⟨fun i => ?_,fun i => by simpa only [map_zero,norm_zero] using pow_nonneg hR i⟩
    rw [PowerSeries.coeff_one]
    split_ifs with hi
    · subst i
      simp
    · simpa only [norm_zero] using pow_nonneg hR i
  | succ n ih =>
    let Q := (jetPadePair q a b c d n).1
    let P := (jetPadePair q a b c d n).2
    let Q' := PowerSeries.rescale q (Q : F⟦X⟧)
    let P' := PowerSeries.rescale q (P : F⟦X⟧)
    have hQ (i : ℕ) : ‖PowerSeries.coeff i Q'‖ ≤ B^n*R^i := by
      simpa only [Q', pow_zero, one_mul] using
        jet_geometric_rescale q (Q : F⟦X⟧) hR (pow_nonneg hB n) hq ih.1
          (fun i hi => by omega : ∀ i < 0, PowerSeries.coeff i (Q : F⟦X⟧) = 0) i
    have hP (i : ℕ) : ‖PowerSeries.coeff i P'‖ ≤ B^n*R^i := by
      simpa only [P', pow_zero, one_mul] using
        jet_geometric_rescale q (P : F⟦X⟧) hR (pow_nonneg hB n) hq ih.2
          (fun i hi => by omega : ∀ i < 0, PowerSeries.coeff i (P : F⟦X⟧) = 0) i
    have hterm (a₀ b₀ f₀ g₀ : F⟦X⟧)
        (ha₀ : ∀ i, ‖PowerSeries.coeff i a₀‖ ≤ M*(R/2)^i)
        (hb₀ : ∀ i, ‖PowerSeries.coeff i b₀‖ ≤ M*(R/2)^i)
        (hf₀ : ∀ i, ‖PowerSeries.coeff i f₀‖ ≤ B^n*R^i)
        (hg₀ : ∀ i, ‖PowerSeries.coeff i g₀‖ ≤ B^n*R^i)
        (i : ℕ) :
        ‖PowerSeries.coeff i (PowerSeries.C (d.coeff 0)⁻¹ * (a₀*f₀-b₀*g₀))‖ ≤ B^(n+1)*R^i := by
      have hu := jet_geometric_product a₀ f₀ hR hM (pow_nonneg hB n) ha₀ hf₀
      have hv := jet_geometric_product b₀ g₀ hR hM (pow_nonneg hB n) hb₀ hg₀
      have hsub := jet_geometric_sub (a₀*f₀) (b₀*g₀) hu hv
      refine (jet_geometric_C_mul (d.coeff 0)⁻¹ _ hsub i).trans_eq ?_
      rw [pow_succ]
      dsimp [B]
      ring
    simp only [jetPadePair, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_C,
      jetPolyScale_series]
    exact ⟨hterm _ _ _ _ hd hb hQ hP, hterm _ _ _ _ ha hc hP hQ⟩

end Thin
