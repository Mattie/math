module

public import Ordinary
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.Padics.Complex
public import DegreeNecessary
public import DegreeOrbit
public import DegreeWitness
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.LiminfLimsup
public import FieldIndex
public import FieldResidue
public import FieldLimsup
public import FieldBound
public import ThirdUpper
public import ThirdExample
public import ThinTower

@[expose] public section

/-!
# Sharp zero counts on the open exponential disk

The statements use only Mathlib objects. In particular the order of vanishing
is analyticOrderAt, the coefficients are ordinary polynomial coefficients,
and the split condition uses the inclusion of the p-adic integers.
-/

namespace Expo.PadicDisk

theorem split_maximum (p : ℕ) [Fact p.Prime] {n b : ℕ} (hn : n ≤ p) (hb : 1 ≤ b)
    (hlo : (b + 1) * (b + 2) / 2 ≤ n) (hhi : n < (b + 2) * (b + 3) / 2) :
    IsGreatest
      {m : ℕ | ∃ (U : Finset ℕ) (d : ℕ → ℕ) (x : ℕ → ℂ_[p]) (c : ℕ → ℕ → ℂ_[p]),
        (∑ i ∈ U, d i) ≤ n ∧
        (∀ i ∈ U, ‖x i‖ ≤ 1) ∧
        (∀ i ∈ U, ∃ a : ℤ_[p], algebraMap ℚ_[p] ℂ_[p] (a : ℚ_[p]) = x i) ∧
        (let F := fun z : ℂ_[p] =>
           ∑ i ∈ U, (∑ h ∈ Finset.range (d i), c h i * z ^ h) * NormedSpace.exp (x i * z)
         (∃ z : ℂ_[p], ‖z‖ < ((p : ℝ)⁻¹) ^ (((p - 1 : ℕ) : ℝ)⁻¹) ∧ F z ≠ 0) ∧
         ∃ (s : Finset ℂ_[p]) (l : ℂ_[p] → ℕ),
           (∀ z ∈ s, ‖z‖ < ((p : ℝ)⁻¹) ^ (((p - 1 : ℕ) : ℝ)⁻¹) ∧
             (l z : ℕ∞) ≤ analyticOrderAt F z) ∧
           (∑ z ∈ s, l z) = m)}
      (b * p + if n + 1 = (b + 2) * (b + 3) / 2 then 1 else 0) := by
  have h := exact_split p hn hb hlo hhi
  rw [counts_eq] at h
  exact h

theorem split_two (p : ℕ) [Fact p.Prime] :
    IsGreatest
      {m : ℕ | ∃ (U : Finset ℕ) (d : ℕ → ℕ) (x : ℕ → ℂ_[p]) (c : ℕ → ℕ → ℂ_[p]),
        (∑ i ∈ U, d i) ≤ 2 ∧
        (∀ i ∈ U, ‖x i‖ ≤ 1) ∧
        (∀ i ∈ U, ∃ a : ℤ_[p], algebraMap ℚ_[p] ℂ_[p] (a : ℚ_[p]) = x i) ∧
        (let F := fun z : ℂ_[p] =>
           ∑ i ∈ U, (∑ h ∈ Finset.range (d i), c h i * z ^ h) * NormedSpace.exp (x i * z)
         (∃ z : ℂ_[p], ‖z‖ < ((p : ℝ)⁻¹) ^ (((p - 1 : ℕ) : ℝ)⁻¹) ∧ F z ≠ 0) ∧
         ∃ (s : Finset ℂ_[p]) (l : ℂ_[p] → ℕ),
           (∀ z ∈ s, ‖z‖ < ((p : ℝ)⁻¹) ^ (((p - 1 : ℕ) : ℝ)⁻¹) ∧
             (l z : ℕ∞) ≤ analyticOrderAt F z) ∧
           (∑ z ∈ s, l z) = m)}
      1 := by
  have h := counts_split_two p
  rw [counts_eq] at h
  exact h

theorem unrestricted_maximum (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 2 ≤ n) :
    IsGreatest
      {m : ℕ | ∃ (U : Finset ℕ) (d : ℕ → ℕ) (x : ℕ → ℂ_[p]) (c : ℕ → ℕ → ℂ_[p]),
        (∑ i ∈ U, d i) ≤ n ∧
        (∀ i ∈ U, ‖x i‖ ≤ 1) ∧
        (let F := fun z : ℂ_[p] =>
           ∑ i ∈ U, (∑ h ∈ Finset.range (d i), c h i * z ^ h) * NormedSpace.exp (x i * z)
         (∃ z : ℂ_[p], ‖z‖ < ((p : ℝ)⁻¹) ^ (((p - 1 : ℕ) : ℝ)⁻¹) ∧ F z ≠ 0) ∧
         ∃ (s : Finset ℂ_[p]) (l : ℂ_[p] → ℕ),
           (∀ z ∈ s, ‖z‖ < ((p : ℝ)⁻¹) ^ (((p - 1 : ℕ) : ℝ)⁻¹) ∧
             (l z : ℕ∞) ≤ analyticOrderAt F z) ∧
           (∑ z ∈ s, l z) = m)}
      (p ^ (n - 2)) := by
  have h := exact_unrestricted p hn
  rw [counts_eq] at h
  simp only [ordinary,implies_true,true_and] at h
  exact h

end Expo.PadicDisk

/-! # Least extension degree for attaining the absolute maximum

Only the frequencies are constrained to the intermediate field. The coefficients
and zeros lie in the completed algebraic closure throughout.
-/

namespace Expo.PadicDisk

open Finset

private theorem monomial (p : ℕ) [Fact p.Prime] (m : ℕ) :
    m ∈ counts ℂ_[p] (radius p) (m+1) (fun y => y ∈ (⊥ : IntermediateField ℚ_[p] ℂ_[p])) := by
  obtain ⟨hr,hr1,hrad⟩ := radius_spec p
  let U : Finset ℕ := {0}
  let x : ℕ → ℂ_[p] := fun _ => 0
  let d : ℕ → ℕ := fun _ => m+1
  let w : ℕ → ℕ → ℂ_[p] := fun h _ => if h = m then 1 else 0
  let A : ℕ → ℂ_[p] := Moments.hasseRow U d x w
  have e (i : ℕ) : A i = if i = m then 1 else 0 := by
    simp only [A,Moments.hasseRow,U,d,x,w,sum_singleton,smul_eq_mul]
    rw [Finset.sum_eq_single_of_mem m (by simp)]
    · rcases lt_trichotomy i m with h|h|h
      · simp [Nat.choose_eq_zero_of_lt h,h.ne]
      · simp [h]
      · simp [zero_pow (Nat.sub_pos_of_lt h).ne',h.ne']
    · intro j _ hj
      simp [hj]
  have hw : Winner.Wins p (radius p) A m := by
    have hh : 0 < Winner.weight p (radius p) A m := by
      rw [Winner.weight,e,ite_eq_left rfl,norm_one,mul_one]
      exact pow_pos hr _
    have hz (i : ℕ) (hi : i ≠ m) : Winner.weight p (radius p) A i = 0 := by
      rw [Winner.weight,e,ite_eq_right hi,norm_zero,mul_zero]
    refine ⟨by simp [e],fun i hi => by rw [hz i hi.ne]; exact hh,fun i => ?_⟩
    by_cases hi : i = m
    · rw [hi]
    · exact le_trans (hz i hi).le hh.le
  exact ⟨U,d,x,w,by simp [U,d],fun _ _ => ⟨by simp [x],zero_mem _⟩,
    ⟨m,hw.1⟩,(hw.count Fact.out hr hr1 hrad).1⟩

private theorem attain (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 2 ≤ n) :
    ∃ (E : IntermediateField ℚ_[p] ℂ_[p]) (_ : FiniteDimensional ℚ_[p] E),
      Module.finrank ℚ_[p] E ≤ max 1 (n - (if p = 2 then 3 else 2)) ∧
      p ^ (n-2) ∈ counts ℂ_[p] (radius p) n (fun y => y ∈ E) := by
  let d := n - (if p = 2 then 3 else 2)
  by_cases hd : 1 ≤ d
  · obtain ⟨E,hE,a,hdeg,ha,horb⟩ := Degree.orbit p d hd
    refine ⟨E,hE,hdeg.trans (le_max_right _ _),?_⟩
    have hw := Degree.witness p d hd E a ha horb
    have h1 : d + (if p = 2 then 1 else 0) = n-2 := by
      unfold d at *
      split_ifs at * <;> omega
    have h2 : d + (if p = 2 then 3 else 2) = n := by
      unfold d at *
      split_ifs at * <;> omega
    rwa [h1,h2] at hw
  · refine ⟨⊥, inferInstance, ?_,?_⟩
    · simp
    · have hsmall : p ^ (n - 2) + 1 = n := by
        unfold d at hd
        split_ifs at hd with he
        · rcases show n = 2 ∨ n = 3 by omega with rfl | rfl <;> norm_num [he]
        · rw [show n = 2 by omega]
          simp
      simpa only [hsmall] using monomial p (p ^ (n - 2))

theorem minimum_degree (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 2 ≤ n) :
    IsLeast
      {d : ℕ | ∃ (E : IntermediateField ℚ_[p] ℂ_[p]) (_ : FiniteDimensional ℚ_[p] E),
        Module.finrank ℚ_[p] E = d ∧
        ∃ (U : Finset ℕ) (b : ℕ → ℕ) (x : ℕ → ℂ_[p]) (c : ℕ → ℕ → ℂ_[p]),
          (∑ i ∈ U, b i) ≤ n ∧
          (∀ i ∈ U, ‖x i‖ ≤ 1) ∧
          (∀ i ∈ U, x i ∈ E) ∧
          (let F := fun z : ℂ_[p] =>
             ∑ i ∈ U, (∑ h ∈ Finset.range (b i), c h i * z ^ h) * NormedSpace.exp (x i * z)
           (∃ z : ℂ_[p], ‖z‖ < ((p : ℝ)⁻¹) ^ (((p - 1 : ℕ) : ℝ)⁻¹) ∧ F z ≠ 0) ∧
           ∃ (s : Finset ℂ_[p]) (l : ℂ_[p] → ℕ),
             (∀ z ∈ s, ‖z‖ < ((p : ℝ)⁻¹) ^ (((p - 1 : ℕ) : ℝ)⁻¹) ∧
               (l z : ℕ∞) ≤ analyticOrderAt F z) ∧
             (∑ z ∈ s, l z) = p ^ (n - 2))}
      (max 1 (n - (if p = 2 then 3 else 2))) := by
  constructor
  · obtain ⟨E,hE,hdeg,h⟩ := attain p hn
    refine ⟨E,hE,hdeg.antisymm (Degree.necessary E hn h),?_⟩
    rw [counts_eq] at h
    exact h
  · rintro d ⟨E,hE,rfl,h⟩
    apply Degree.necessary E hn
    rw [counts_eq]
    exact h

end Expo.PadicDisk

/-! # The sharp upper envelope in a fixed finite extension

The parameters are recognized by the least positive valuation and the
least positive power of Frobenius which fixes every residue.
-/

namespace Expo.PadicDisk

theorem fixed_envelope (p : ℕ) [Fact p.Prime] (E : IntermediateField ℚ_[p] ℂ_[p])
    [FiniteDimensional ℚ_[p] E] :
    ∃ (e f : ℕ) (t u : ℂ_[p]),
      1 ≤ e ∧ 1 ≤ f ∧
      t ∈ E ∧ ‖t‖ < 1 ∧ ‖t‖ ^ e = ‖(p : ℂ_[p])‖ ∧
      (∀ y : ℂ_[p], y ∈ E → ‖y‖ < 1 → ‖y‖ ≤ ‖t‖) ∧
      (∀ y : ℂ_[p], y ∈ E → ‖y‖ ≤ 1 → ‖y ^ (p ^ f) - y‖ < 1) ∧
      u ∈ E ∧ ‖u‖ ≤ 1 ∧
      (∀ i < f - 1, ‖u ^ (p ^ (f - 1)) - u ^ (p ^ i)‖ = 1) ∧
      ∃ Z : ℕ → ℕ,
        (∀ n : ℕ, 2 ≤ n →
          IsGreatest
            {m : ℕ | ∃ (U : Finset ℕ) (b : ℕ → ℕ) (x : ℕ → ℂ_[p]) (c : ℕ → ℕ → ℂ_[p]),
              (∑ i ∈ U, b i) ≤ n ∧
              (∀ i ∈ U, ‖x i‖ ≤ 1) ∧
              (∀ i ∈ U, x i ∈ E) ∧
              (let F := fun z : ℂ_[p] =>
                 ∑ i ∈ U, (∑ h ∈ Finset.range (b i), c h i * z ^ h) * NormedSpace.exp (x i * z)
               (∃ z : ℂ_[p], ‖z‖ < ((p : ℝ)⁻¹) ^ (((p - 1 : ℕ) : ℝ)⁻¹) ∧ F z ≠ 0) ∧
               ∃ (s : Finset ℂ_[p]) (l : ℂ_[p] → ℕ),
                 (∀ z ∈ s, ‖z‖ < ((p : ℝ)⁻¹) ^ (((p - 1 : ℕ) : ℝ)⁻¹) ∧
                   (l z : ℕ∞) ≤ analyticOrderAt F z) ∧
                 (∑ z ∈ s, l z) = m)}
            (Z n)) ∧
        (∀ n : ℕ, 2 ≤ n → Z n < p ^ f * (n + e * Nat.clog p n - 1)) ∧
        Filter.limsup
          (fun n : ℕ => ((Z n : ℝ) / (p : ℝ) ^ f - (n : ℝ)) / Real.logb p n)
          Filter.atTop = (e : ℝ) := by
  have hp : p.Prime := Fact.out
  obtain ⟨e,t,he,ht,ht1,htp,hmax⟩ := Envelope.ramification p E
  obtain ⟨f,u,hf,hres,hu,hi,horb⟩ := Envelope.residue p E
  let Z (n : ℕ) := sSup (counts ℂ_[p] (radius p) n (fun x => x ∈ E))
  have hupper (n : ℕ) (hn : 2 ≤ n) :
      Z n < p ^ f * (n + e * Nat.clog p n - 1) :=
    Envelope.upper E hn he hf t ht1 htp hmax hres (Envelope.maximum E hn).1
  refine ⟨e,f,t,u,he,hf,ht,ht1,htp,hmax,hres,hu,hi,horb,Z,?_,hupper,?_⟩
  · intro n hn
    have h := Envelope.maximum E hn
    change IsGreatest (counts ℂ_[p] (radius p) n (fun x => x ∈ E)) (Z n) at h
    rw [counts_eq] at h
    exact h
  · apply Envelope.sharp hp he hf Z hupper
    intro a b hba hb
    have lo := Envelope.lower E hf t u ht ht1 htp he hu hi horb a b hba hb
    exact (Envelope.maximum E (n := p ^ a - e * (a-b-2) + f + 1) (by omega)).2 lo

end Expo.PadicDisk

/-!
# Sharp third term for zero counts over a fixed local field

The forward inequality holds at every order at least two. The reverse
inequality, with the same error constant, holds at arbitrarily large orders.
The height is the first power-tower index reaching the given order.
-/

namespace Expo.PadicDisk

theorem third_term (p : ℕ) [Fact p.Prime] (E : IntermediateField ℚ_[p] ℂ_[p])
    [FiniteDimensional ℚ_[p] E] :
    ∃ (e f : ℕ) (t u : ℂ_[p]),
      1 ≤ e ∧ 1 ≤ f ∧
      t ∈ E ∧ ‖t‖ < 1 ∧ ‖t‖ ^ e = ‖(p : ℂ_[p])‖ ∧
      (∀ y : ℂ_[p], y ∈ E → ‖y‖ < 1 → ‖y‖ ≤ ‖t‖) ∧
      (∀ y : ℂ_[p], y ∈ E → ‖y‖ ≤ 1 → ‖y ^ (p ^ f) - y‖ < 1) ∧
      u ∈ E ∧ ‖u‖ ≤ 1 ∧
      (∀ i < f - 1, ‖u ^ (p ^ (f - 1)) - u ^ (p ^ i)‖ = 1) ∧
      ∃ Z : ℕ → ℕ,
        (∀ n : ℕ, 2 ≤ n →
          IsGreatest
            {m : ℕ | ∃ (U : Finset ℕ) (b : ℕ → ℕ) (x : ℕ → ℂ_[p]) (c : ℕ → ℕ → ℂ_[p]),
              (∑ i ∈ U, b i) ≤ n ∧
              (∀ i ∈ U, ‖x i‖ ≤ 1) ∧
              (∀ i ∈ U, x i ∈ E) ∧
              (let F := fun z : ℂ_[p] =>
                 ∑ i ∈ U, (∑ h ∈ Finset.range (b i), c h i * z ^ h) * NormedSpace.exp (x i * z)
               (∃ z : ℂ_[p], ‖z‖ < ((p : ℝ)⁻¹) ^ (((p - 1 : ℕ) : ℝ)⁻¹) ∧ F z ≠ 0) ∧
               ∃ (s : Finset ℂ_[p]) (l : ℂ_[p] → ℕ),
                 (∀ z ∈ s, ‖z‖ < ((p : ℝ)⁻¹) ^ (((p - 1 : ℕ) : ℝ)⁻¹) ∧
                   (l z : ℕ∞) ≤ analyticOrderAt F z) ∧
                 (∑ z ∈ s, l z) = m)}
            (Z n)) ∧
        ∃ C : ℕ,
          (∀ n : ℕ, 2 ≤ n →
            (p - 1) * (Z n / (p ^ f)) +
              e * (sInf {i : ℕ | n ≤ (fun x : ℕ => p ^ x)^[i] 1}) ≤
            (p - 1) * (n + e * Nat.clog p n) + C) ∧
          (∀ N : ℕ, ∃ n : ℕ, 2 ≤ n ∧ N ≤ n ∧
            (p - 1) * (n + e * Nat.clog p n) ≤
            (p - 1) * (Z n / (p ^ f)) +
              e * (sInf {i : ℕ | n ≤ (fun x : ℕ => p ^ x)^[i] 1}) + C) := by
  have hp : p.Prime := Fact.out
  obtain ⟨e,t,he,ht,ht1,htp,hmax⟩ := Envelope.ramification p E
  obtain ⟨f,u,hf,hres,hu,hi,horb⟩ := Envelope.residue p E
  let Z (n : ℕ) := sSup (counts ℂ_[p] (radius p) n (fun x => x ∈ E))
  obtain ⟨D,hD⟩ := Third.upper E he hf t ht ht1 htp hmax hres
  obtain ⟨C,hC⟩ := Third.thin_tower hp he hf
  refine ⟨e,f,t,u,he,hf,ht,ht1,htp,hmax,hres,hu,hi,horb,Z,?_,C+D,?_,?_⟩
  · intro n hn
    have h := Envelope.maximum E hn
    change IsGreatest (counts ℂ_[p] (radius p) n (fun x => x ∈ E)) (Z n) at h
    rw [counts_eq] at h
    exact h
  · intro n hn
    exact (hD n (Z n) hn (Envelope.maximum E hn)).trans
      (Nat.add_le_add_left (Nat.le_add_left _ _) _)
  · intro N
    obtain ⟨a,k,hk,hn,hN,hs,hthin⟩ := hC N
    let n := p ^ a - k + f + 1
    have hex := Third.example_lower E hf t u ht ht1 htp he hu hi horb a k hk hs
    have hZ : p ^ (a+f) ≤ Z n := (Envelope.maximum E hn).2 hex
    have hdiv : p ^ a ≤ Z n / p ^ f := by
      rw [Nat.le_div_iff_mul_le (pow_pos hp.pos f), ← pow_add]
      exact hZ
    refine ⟨n,hn,hN,hthin.trans ?_⟩
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hdiv) _)
      (Nat.le_add_right _ _)

end Expo.PadicDisk
