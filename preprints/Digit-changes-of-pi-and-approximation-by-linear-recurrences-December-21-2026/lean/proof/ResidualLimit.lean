import ResidualExpectation

namespace PiClose
open Real Filter Set
open scoped Topology BigOperators

noncomputable def hazardLogMax {m : ℕ} (hm : 0 < m) (b : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i => |b i|)

theorem hazardLog_le_max {m : ℕ} (hm : 0 < m) (b : Fin m → ℝ) (i : Fin m) :
    |b i| ≤ hazardLogMax hm b :=
  Finset.le_sup' (f := fun i : Fin m => |b i|) (Finset.mem_univ i)

theorem hazardLogMax_le {m : ℕ} (hm : 0 < m) {b : Fin m → ℝ} {B : ℝ}
    (hb : ∀ i, |b i| ≤ B) : hazardLogMax hm b ≤ B := by
  unfold hazardLogMax
  exact Finset.sup'_le _ _ (fun i _ => hb i)

private theorem hazardResidualSlack_zero {m n : ℕ} (hm : 0 < m) (A B e : ℝ) :
    hazardResidualSlack m n A B e 0 =
      exp B * (A * max A e + B^2 / (2 * (m : ℝ)) * n) := by
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
  unfold hazardResidualSlack
  simp only [add_zero, zero_add]
  field_simp

theorem hazardResidualMean_eventually_le {Θ Ω : Type*} {m : ℕ} {l : Filter Θ}
    (hm : 0 < m) (p : Θ → Ω → ℝ) (L : Θ → Ω → Fin m → ℝ) (b : Fin m → ℝ)
    {A B e : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B)
    (hb : ∀ i, |b i| ≤ B)
    (hp : ∀ᶠ θ in l, (∀ a, 0 ≤ p θ a) ∧ Summable (p θ) ∧ (∑' a, p θ a) = 1)
    (hbox : ∀ δ : ℝ, 0 < δ → ∀ᶠ θ in l,
      ∀ a i, -A - δ ≤ L θ a i ∧ L θ a i ≤ b i + δ)
    (hcenter : Tendsto (fun θ => ∑ i, hazardExpectation (p θ) (fun a => L θ a i)) l (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ θ in l, hazardResidualMean (p θ) (L θ) ≤
      exp B * (A * max A e + B^2 / (2 * (m : ℝ)) *
        (Finset.univ.filter fun i => e < |b i|).card) + η := by
  classical
  let n := (Finset.univ.filter fun i => e < |b i|).card
  let C := exp B * (A * max A e + B^2 / (2 * (m : ℝ)) * n)
  have hC : hazardResidualSlack m n A B e 0 = C := hazardResidualSlack_zero hm A B e
  have hcont : ContinuousAt (hazardResidualSlack m n A B e) 0 := by
    unfold hazardResidualSlack
    fun_prop
  have hnear : ∀ᶠ δ : ℝ in 𝓝 0, hazardResidualSlack m n A B e δ < C + η :=
    hcont.eventually (gt_mem_nhds (by rw [hC]; linarith))
  have hnear' : ∀ᶠ δ : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0, hazardResidualSlack m n A B e δ < C + η :=
    hnear.filter_mono nhdsWithin_le_nhds
  have hpδ : ∀ᶠ δ : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hδC⟩ := (hpδ.and hnear').exists
  have hc := hcenter.eventually (gt_mem_nhds hδ)
  filter_upwards [hp, hbox δ hδ, hc] with θ hpθ hboxθ hcθ
  have hR := hazardResidualMean_le_slack (p θ) (L θ) b (e := e) hA hAB hδ.le hb
    hpθ.1 hpθ.2.1 hpθ.2.2 hboxθ hcθ.le
  exact hR.trans hδC.le

/-- The same finite residual upper limit obeys both bounds of Proposition 17. -/
theorem exists_hazardResidual_upper {Θ Ω : Type*} {m : ℕ} {l : Filter Θ} [l.NeBot]
    (hm : 0 < m) (p : Θ → Ω → ℝ) (L : Θ → Ω → Fin m → ℝ) (b : Fin m → ℝ)
    {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (hb : ∀ i, |b i| ≤ B)
    (hp : ∀ᶠ θ in l, (∀ a, 0 ≤ p θ a) ∧ Summable (p θ) ∧ (∑' a, p θ a) = 1)
    (hbox : ∀ δ : ℝ, 0 < δ → ∀ᶠ θ in l,
      ∀ a i, -A - δ ≤ L θ a i ∧ L θ a i ≤ b i + δ)
    (hcenter : Tendsto (fun θ => ∑ i, hazardExpectation (p θ) (fun a => L θ a i)) l (𝓝 0)) :
    ∃ Eo : ℝ, 0 ≤ Eo ∧
      (∀ η : ℝ, 0 < η → ∀ᶠ θ in l, hazardResidualMean (p θ) (L θ) ≤ Eo + η) ∧
      Eo ≤ exp B * A * max A (hazardLogMax hm b) ∧
      ∀ e : ℝ, 0 ≤ e → Eo ≤ exp B * (A * max A e + B^2 / (2 * (m : ℝ)) *
        (Finset.univ.filter fun i => e < |b i|).card) := by
  classical
  let S : Set ℝ := {c | ∀ᶠ θ in l, hazardResidualMean (p θ) (L θ) ≤ c}
  have hS : S.Nonempty := ⟨_, hazardResidualMean_eventually_le hm p L b hA hAB
    (e := 0) hb hp hbox hcenter zero_lt_one⟩
  have hsl (s : ℝ) (hs : s ∈ S) : 0 ≤ s := by
    obtain ⟨θ, hθ, hbound⟩ := (hp.and (show ∀ᶠ θ in l,
      hazardResidualMean (p θ) (L θ) ≤ s from hs)).exists
    exact (hazardResidualMean_nonneg hθ.1 (L θ)).trans hbound
  have hSbd : BddBelow S := ⟨0, fun x hx => hsl x hx⟩
  refine ⟨sInf S, le_csInf hS hsl, ?_, ?_, ?_⟩
  · intro η hη
    have hw : ∃ s ∈ S, s < sInf S + η := by
      by_contra! hno
      have hh := le_csInf hS hno
      linarith
    obtain ⟨s, hs, hlt⟩ := hw
    exact hs.mono fun θ hθ => hθ.trans hlt.le
  · have hmax : 0 ≤ hazardLogMax hm b :=
      (abs_nonneg (b ⟨0, hm⟩)).trans (hazardLog_le_max hm b ⟨0, hm⟩)
    have hzero : (Finset.univ.filter fun i => hazardLogMax hm b < |b i|).card = 0 := by
      apply Finset.card_eq_zero.mpr
      exact Finset.filter_eq_empty_iff.mpr (fun i _ => not_lt_of_ge (hazardLog_le_max hm b i))
    apply le_of_forall_pos_le_add
    intro η hη
    apply csInf_le hSbd
    have h := hazardResidualMean_eventually_le hm p L b (e := hazardLogMax hm b) hA hAB hb hp hbox hcenter hη
    rwa [hzero, Nat.cast_zero, mul_zero, add_zero, ← mul_assoc] at h
  · intro e _
    apply le_of_forall_pos_le_add
    intro η hη
    exact csInf_le hSbd (hazardResidualMean_eventually_le hm p L b hA hAB hb hp hbox hcenter hη)

#print axioms exists_hazardResidual_upper

end PiClose
