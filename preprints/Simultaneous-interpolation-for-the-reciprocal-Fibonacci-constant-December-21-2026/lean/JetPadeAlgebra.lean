module

public import JetResidueEval

@[expose] public section

open Polynomial
open scoped PowerSeries

namespace Thin

variable {F : Type*} [Field F]

noncomputable def jetPolyScale (q : F) (p : F[X]) : F[X] := p.comp (C q*X)

theorem jetPolyScale_coeff (q : F) (p : F[X]) (n : ℕ) :
    (jetPolyScale q p).coeff n = q^n*p.coeff n := by
  rw [jetPolyScale, comp_C_mul_X_coeff]
  ring

theorem jetPolyScale_series (q : F) (p : F[X]) :
    (jetPolyScale q p : F⟦X⟧) = PowerSeries.rescale q (p : F⟦X⟧) := by
  apply PowerSeries.ext
  intro n
  rw [Polynomial.coeff_coe, PowerSeries.coeff_rescale, Polynomial.coeff_coe, jetPolyScale_coeff]

theorem jetPolyScale_degree (q : F) (p : F[X]) :
    (jetPolyScale q p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [jetPolyScale_coeff, coeff_eq_zero_of_natDegree_lt hi, mul_zero]

/-- Iterated projective approximants, normalized by the constant term of
the lower-right entry at each step. -/
noncomputable def jetPadePair (q : F) (a b c d : F[X]) : ℕ → F[X] × F[X]
  | 0 => (1,0)
  | p+1 =>
    let Q := jetPolyScale q (jetPadePair q a b c d p).1
    let P := jetPolyScale q (jetPadePair q a b c d p).2
    let u := C (d.coeff 0)⁻¹
    (u*(d*Q-b*P),u*(a*P-c*Q))

theorem jetPadePair_degree (q : F) (a b c d : F[X]) (L : ℕ)
    (ha : a.natDegree ≤ L) (hb : b.natDegree ≤ L) (hc : c.natDegree ≤ L)
    (hd : d.natDegree ≤ L) (n : ℕ) :
    (jetPadePair q a b c d n).1.natDegree ≤ L*n ∧
    (jetPadePair q a b c d n).2.natDegree ≤ L*n := by
  induction n with
  | zero => simp [jetPadePair]
  | succ n ih =>
    let Q := jetPolyScale q (jetPadePair q a b c d n).1
    let P := jetPolyScale q (jetPadePair q a b c d n).2
    have hQ := (jetPolyScale_degree q _).trans ih.1
    have hP := (jetPolyScale_degree q _).trans ih.2
    have hdeg (e f : F[X]) (he : e.natDegree ≤ L*n+L) (hf : f.natDegree ≤ L*n+L) :
        (C (d.coeff 0)⁻¹*(e-f)).natDegree ≤ L*(n+1) := by
      rw [Nat.mul_succ]
      have h := (natDegree_mul_le (p := C (d.coeff 0)⁻¹) (q := e-f))
      simp only [natDegree_C, zero_add] at h
      exact h.trans (by simpa only [max_self] using natDegree_sub_le_of_le he hf)
    have hh (e f : F[X]) (he : e.natDegree ≤ L) (hf : f.natDegree ≤ L*n) :
        (e*f).natDegree ≤ L*n+L :=
      (natDegree_mul_le (p := e) (q := f)).trans (by simpa only [add_comm] using Nat.add_le_add he hf)
    exact ⟨hdeg _ _ (hh d Q hd hQ) (hh b P hb hP), hdeg _ _ (hh a P ha hP) (hh c Q hc hQ)⟩

theorem jetPadePair_const (q : F) (a b c d : F[X])
    (hb : b.coeff 0 = 0) (hd : d.coeff 0 ≠ 0) (n : ℕ) :
    (jetPadePair q a b c d n).1.coeff 0 = 1 := by
  induction n with
  | zero => simp [jetPadePair]
  | succ n ih =>
    rw [jetPadePair]
    simp only [coeff_C_zero, coeff_sub, mul_coeff_zero, jetPolyScale_coeff, pow_zero, one_mul,
      hb, zero_mul, sub_zero, ih, mul_one, inv_mul_cancel₀ hd]

noncomputable def jetPadeError (q : F) (a b c d : F[X]) (w : F⟦X⟧) (n : ℕ) : F⟦X⟧ :=
  (jetPadePair q a b c d n).1*w-(jetPadePair q a b c d n).2

noncomputable def jetPadeFactor (a b d : F[X]) (w : F⟦X⟧) : F⟦X⟧ :=
  PowerSeries.C (d.coeff 0)⁻¹ * ((a : F⟦X⟧)+(b : F⟦X⟧)*w)

@[simp] theorem jetPadeError_zero (q : F) (a b c d : F[X]) (w : F⟦X⟧) :
    jetPadeError q a b c d w 0 = w := by simp [jetPadeError, jetPadePair]

theorem jetPadeError_step (q : F) (a b c d : F[X]) (w : F⟦X⟧)
    (hw : (c : F⟦X⟧)+(d : F⟦X⟧)*w =
      ((a : F⟦X⟧)+(b : F⟦X⟧)*w)*PowerSeries.rescale q w) (n : ℕ) :
    jetPadeError q a b c d w (n+1) =
      jetPadeFactor a b d w * PowerSeries.rescale q (jetPadeError q a b c d w n) := by
  simp only [jetPadeError, jetPadeFactor, jetPadePair, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_C,
    jetPolyScale_series, map_mul, map_sub]
  generalize PowerSeries.rescale q ((jetPadePair q a b c d n).1 : F⟦X⟧) = Q
  generalize PowerSeries.rescale q ((jetPadePair q a b c d n).2 : F⟦X⟧) = P
  let u := PowerSeries.C (d.coeff 0)⁻¹
  calc
    _ = u*(Q*((c : F⟦X⟧)+(d : F⟦X⟧)*w)-P*((a : F⟦X⟧)+(b : F⟦X⟧)*w)) := by dsimp [u]; ring
    _ = _ := by rw [hw]; dsimp [u]; ring

theorem jetPadeFactor_dvd (q : F) (a b c d : F[X]) (w : F⟦X⟧) (D : ℕ)
    (hdet : X^D ∣ a*d-b*c) (hb : b.coeff 0 = 0) (hd : d.coeff 0 ≠ 0)
    (hw : (c : F⟦X⟧)+(d : F⟦X⟧)*w =
      ((a : F⟦X⟧)+(b : F⟦X⟧)*w)*PowerSeries.rescale q w) :
    PowerSeries.X^D ∣ jetPadeFactor a b d w := by
  let g := (d : F⟦X⟧)-(b : F⟦X⟧)*PowerSeries.rescale q w
  let h := (a : F⟦X⟧)+(b : F⟦X⟧)*w
  have hg : PowerSeries.constantCoeff g ≠ 0 := by
    simpa only [g,map_sub,map_mul,Polynomial.constantCoeff_coe,hb,zero_mul,sub_zero] using hd
  have hmul : h*g = ((a*d-b*c : F[X]) : F⟦X⟧) := by
    rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul]
    calc
      _ = (a : F⟦X⟧)*d-b*((h*PowerSeries.rescale q w)-(d : F⟦X⟧)*w) := by
        dsimp [g,h]
        ring
      _ = _ := by rw [show h*PowerSeries.rescale q w = (c : F⟦X⟧)+(d : F⟦X⟧)*w from hw.symm,
        add_sub_cancel_right]
  obtain ⟨v,hv⟩ := hdet
  have hev : h*g = PowerSeries.X^D * (v : F⟦X⟧) := by
    rw [hmul, hv, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
  have hh : h = PowerSeries.X^D * ((v : F⟦X⟧)*g⁻¹) := by
    rw [← mul_assoc, ← hev, mul_assoc, PowerSeries.mul_inv_cancel _ hg, mul_one]
  change PowerSeries.X^D ∣ PowerSeries.C (d.coeff 0)⁻¹ * h
  rw [hh, mul_left_comm]
  exact dvd_mul_right _ _

end Thin
